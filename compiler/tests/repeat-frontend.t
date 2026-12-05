A repeat loop is kept by the front-end passes: its count is converted to an
integer, and the for loop that contains a repeat loop is unrolled. A repeat
loop with a count of zero is kept as well: it runs no round, but it is not
removed.

The program after typing.

  $ ../jasminc -arch x86-64 -until_typing -ptyping success/frontend/riscv/repeat.jazz
  /* -------------------------------------------------------------------- */
  /* After typing */
  
  param int N = 3;
  
  fn body (reg u64 x) -> (reg u64) {
    x = x +64u (64u) 1; /* u64 */
    return x;
  }
  
  export
  fn f (reg u64 x, reg u64 n) -> (reg u64) {
    reg u64 c;
    c = n; /* u64 */
    repeat 4 {
      x = body(x);
    }
    repeat N {
      x = x +64u (64u) 2; /* u64 */
    }
    repeat 4 + N {
      x = x +64u (64u) 3; /* u64 */
    }
    repeat 0 {
      x = x +64u (64u) 4; /* u64 */
    }
    repeat (uint /* of u64 */) c {
      x = x +64u (64u) 5; /* u64 */
    }
    inline int i;
    for i = 0 to 2 {
      repeat 2 {
        x = x +64u (64u) i; /* u64 */
      }
    }
    repeat 2 {
      repeat 3 {
        if x !=64u (64u) 0 {
          x = x -64u (64u) 1; /* u64 */
        }
      }
    }
    repeat 2 {
      while (x >u (64u) 10) {
        x = x >>64u (8u) 1; /* u64 */
      }
    }
    return x;
  }
  
  

The program after register allocation.

  $ ../jasminc -arch x86-64 -until_ralloc -pralloc success/frontend/riscv/repeat.jazz
  /* -------------------------------------------------------------------- */
  /* After register allocation */
  
  global data:
     
  /* alignment = u64; argument alignment = [8];
     stack size = 8 + 0; max stack size = 8;
     max call depth = 1;
     saved register = ;
     saved stack = none;
     return_addr = RSP + 0 */
  fn body (reg u64 RAX.62) -> (reg u64) {
    reg bool OF.87;
    reg bool SF.88;
    reg bool ZF.89;
    reg bool PF.90;
    
    OF.87, SF.88, PF.90, ZF.89, RAX.62 = #INC_64(RAX.62);
    return (RAX.62);
  }
  
  /* alignment = u64; argument alignment = [8, 8];
     stack size = 0 + 0; max stack size = 8;
     max call depth = 2;
     saved register = ;
     saved stack = in reg R10.52;
     return_addr = _ */
  export
  fn f (reg u64 RDI.55, reg u64 RSI.56) -> (reg u64) {
    reg u64 RCX.61;
    reg u64 RAX.62;
    reg bool OF.87;
    reg bool SF.88;
    reg bool ZF.89;
    reg bool PF.90;
    reg bool CF.91;
    
    RAX.62 = #MOV_64(RDI.55);
    RCX.61 = #MOV_64(RSI.56);
    RCX.61 = #MOV_64(RCX.61);
    repeat 4 {
      RAX.62 = body(RAX.62);
    }
    repeat 3 {
      OF.87, CF.91, SF.88, PF.90, ZF.89, RAX.62 = #ADD_64(RAX.62, (64u) 2);
    }
    repeat 7 {
      OF.87, CF.91, SF.88, PF.90, ZF.89, RAX.62 = #ADD_64(RAX.62, (64u) 3);
    }
    repeat 0 {
      OF.87, CF.91, SF.88, PF.90, ZF.89, RAX.62 = #ADD_64(RAX.62, (64u) 4);
    }
    repeat (uint /* of u64 */) RCX.61 {
      OF.87, CF.91, SF.88, PF.90, ZF.89, RAX.62 = #ADD_64(RAX.62, (64u) 5);
    }
    repeat 2 {
      
    }
    repeat 2 {
      OF.87, SF.88, PF.90, ZF.89, RAX.62 = #INC_64(RAX.62);
    }
    repeat 2 {
      repeat 3 {
        OF.87, CF.91, SF.88, PF.90, ZF.89 = #CMP_64(RAX.62, (64u) 0);
        if ! ZF.89 {
          OF.87, SF.88, PF.90, ZF.89, RAX.62 = #DEC_64(RAX.62);
        }
      }
    }
    repeat 2 {
      while {
        OF.87, CF.91, SF.88, PF.90, ZF.89 = #CMP_64(RAX.62, (64u) 10);
      } (! CF.91 && ! ZF.89) {
        OF.87, CF.91, SF.88, PF.90, ZF.89, RAX.62 = #SHR_64(RAX.62, (8u) 1);
      }
    }
    RAX.62 = #MOV_64(RAX.62);
    return (RAX.62);
  }
  
  



The same passes on the architectures with 32-bit words, with a 32-bit version
of the program (the typing output does not depend on the architecture). There
the count stays an ordinary variable: it is not forced to a register.

  $ ../jasminc -arch cortex-m4 -until_ralloc -pralloc success/frontend/riscv/repeat32.jazz
  warning: support of the ARM M-profile architectures is experimental
  /* -------------------------------------------------------------------- */
  /* After register allocation */
  
  global data:
     
  /* alignment = u8; argument alignment = [8];
     stack size = 0 + 0; max stack size = 0;
     max call depth = 1;
     saved register = ;
     saved stack = none;
     return_addr = lr.171 */
  fn body (reg u32 r0.184) -> (reg u32) {
    
    r0.184 = #ADD(r0.184, (32u) 1);
    return (r0.184);
  }
  
  /* alignment = u8; argument alignment = [8, 8];
     stack size = 0 + 0; max stack size = 0;
     max call depth = 2;
     saved register = ;
     saved stack = none;
     return_addr = _ */
  export
  fn f (reg u32 r0.184, reg u32 r1.183) -> (reg u32) {
    reg bool VF.185;
    reg bool CF.186;
    reg bool ZF.187;
    reg bool NF.188;
    
    r0.184 = #MOV(r0.184);
    r1.183 = #MOV(r1.183);
    r1.183 = #MOV(r1.183);
    repeat 4 {
      r0.184 = body(r0.184);
    }
    repeat 3 {
      r0.184 = #ADD(r0.184, (32u) 2);
    }
    repeat 7 {
      r0.184 = #ADD(r0.184, (32u) 3);
    }
    repeat 0 {
      r0.184 = #ADD(r0.184, (32u) 4);
    }
    repeat (uint /* of u32 */) r1.183 {
      r0.184 = #ADD(r0.184, r1.183);
    }
    repeat 2 {
      
    }
    repeat 2 {
      r0.184 = #ADD(r0.184, (32u) 1);
    }
    repeat 2 {
      repeat 3 {
        NF.188, ZF.187, CF.186, VF.185 = #CMP(r0.184, (32u) 0);
        if ! ZF.187 {
          r0.184 = #SUB(r0.184, (32u) 1);
        }
      }
    }
    repeat 2 {
      while {
        NF.188, ZF.187, CF.186, VF.185 = #CMP(r0.184, (32u) 10);
      } (CF.186 && ! ZF.187) {
        r0.184 = #LSR(r0.184, (8u) 1);
      }
    }
    r0.184 = #MOV(r0.184);
    return (r0.184);
  }
  
  

  $ ../jasminc -arch riscv -until_ralloc -pralloc success/frontend/riscv/repeat32.jazz
  warning: support of the RISC-V architecture is experimental
  /* -------------------------------------------------------------------- */
  /* After register allocation */
  
  global data:
     
  /* alignment = u8; argument alignment = [8];
     stack size = 0 + 0; max stack size = 0;
     max call depth = 1;
     saved register = ;
     saved stack = none;
     return_addr = ra.130 */
  fn body (reg u32 x10.123) -> (reg u32) {
    
    x10.123 = #ADDI(x10.123, (32u) 1);
    return (x10.123);
  }
  
  /* alignment = u8; argument alignment = [8, 8];
     stack size = 0 + 0; max stack size = 0;
     max call depth = 2;
     saved register = ;
     saved stack = none;
     return_addr = _ */
  export
  fn f (reg u32 x10.123, reg u32 x11.122) -> (reg u32) {
    reg u32 ra.130;
    
    x10.123 = #MV(x10.123);
    x11.122 = #MV(x11.122);
    x11.122 = #MV(x11.122);
    repeat 4 {
      x10.123 = body(x10.123);
    }
    repeat 3 {
      x10.123 = #ADDI(x10.123, (32u) 2);
    }
    repeat 7 {
      x10.123 = #ADDI(x10.123, (32u) 3);
    }
    repeat 0 {
      x10.123 = #ADDI(x10.123, (32u) 4);
    }
    repeat (uint /* of u32 */) x11.122 {
      x10.123 = #ADD(x10.123, x11.122);
    }
    repeat 2 {
      
    }
    repeat 2 {
      x10.123 = #ADDI(x10.123, (32u) 1);
    }
    repeat 2 {
      repeat 3 {
        if x10.123 !=32u (32u) 0 {
          x10.123 = #ADDI(x10.123, (32u) -1);
        }
      }
    }
    repeat 2 {
      while {
        ra.130 = #LI((32u) 10); /* :r */
      } (x10.123 >u ra.130) {
        x10.123 = #SRLI(x10.123, (8u) 1);
      }
    }
    x10.123 = #MV(x10.123);
    return (x10.123);
  }
  
  
