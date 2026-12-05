A repeat loop around a single STOS is printed as the instruction `rep stos`,
without label or jump: the count is in RCX and the loop is done by the
hardware. A count of zero is allowed: `rep stos` then does nothing, as the
loop runs no round.

AT&T syntax.

  $ ../jasminc -arch x86-64 -system linux \
  >   success/x86-64/rep_stos.jazz -o att.s
  $ awk '/^memset[0-9]+:$/ { p = 1 } p; /^\tret$/ { p = 0 }' att.s
  memset64:
  	movq	%rsi, %rcx
  	movq	%rdx, %rax
  	rep stosq
  	movq	%rdi, %rax
  	ret
  memset8:
  	movq	%rsi, %rcx
  	movb	%dl, %al
  	rep stosb
  	movq	%rdi, %rax
  	ret

Intel syntax.

  $ ../jasminc -arch x86-64 -system linux -intel \
  >   success/x86-64/rep_stos.jazz -o intel.s
  $ awk '/^memset[0-9]+:$/ { p = 1 } p; /^\tret$/ { p = 0 }' intel.s
  memset64:
  	mov 	rcx, rsi
  	mov 	rax, rdx
  	rep stosq
  	mov 	rax, rdi
  	ret
  memset8:
  	mov 	rcx, rsi
  	mov 	al, dl
  	rep stosb
  	mov 	rax, rdi
  	ret

The linear program. The loop is entered by a jump to its end, as a while loop
is. In order: a loop begin on the count (RCX), a goto to the first label, the
second label, the STOS operation, the first label, and a loop end that tests
RCX, commits the decremented count to RCX when it jumps, and jumps back to the
second label while RCX is not zero. With a count of zero the loop end is
reached first, finds RCX equal to zero, and leaves the loop without running the
STOS.

  $ ../jasminc -arch x86-64 -system linux -plinear \
  >   success/x86-64/rep_stos.jazz -o linear.s > linear.txt
  $ awk '/^fn memset8 /{ p = 1 } p; /^}$/ { p = 0 }' linear.txt
  fn memset8 (reg u64 RDI, reg u64 RSI, reg u64 RDX) -> (u64) {
    RCX = MOV_64(RSI);
    RAX = MOV_8(RDX);
    Loop begin RCX;
    Goto memset8.1;
    Label 2;
    [:u8 RDI], RDI = STOS_8(RAX, RDI);
    Label 1;
    Loop end commit RCX, if RCX !=64u (64u) 0 goto 2;
    RAX = MOV_64(RDI)
    return RAX
  }
