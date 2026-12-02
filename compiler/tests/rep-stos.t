A repeat loop around a single STOS is printed as the instruction `rep stos`,
without label or jump: the count is in RCX and the loop is done by the
hardware.

AT&T syntax.

  $ ../jasminc -arch x86-64 -system linux \
  >   success/x86-64/rep_stos.jazz -o att.s
  $ awk '/^memset[0-9]+:$/ { p = 1 } p; /^\tret$/ { p = 0 }' att.s
  memset64:
  	movq	%rsi, %rcx
  	movq	%rdx, %rax
  	andq	$255, %rcx
  	incq	%rcx
  	rep stosq
  	movq	%rdi, %rax
  	ret
  memset8:
  	movq	%rsi, %rcx
  	movb	%dl, %al
  	andq	$255, %rcx
  	incq	%rcx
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
  	and 	rcx, 255
  	inc 	rcx
  	rep stosq
  	mov 	rax, rdi
  	ret
  memset8:
  	mov 	rcx, rsi
  	mov 	al, dl
  	and 	rcx, 255
  	inc 	rcx
  	rep stosb
  	mov 	rax, rdi
  	ret

The linear program: a loop begin on the count (RCX), one internal label, the
STOS operation, and a loop end that commits the decremented count to RCX and
jumps back to the same label while RCX is not zero.

  $ ../jasminc -arch x86-64 -system linux -plinear \
  >   success/x86-64/rep_stos.jazz -o linear.s > linear.txt
  $ awk '/^fn memset8 /{ p = 1 } p; /^}$/ { p = 0 }' linear.txt
  fn memset8 (reg u64 RDI, reg u64 RSI, reg u64 RDX) -> (u64) {
    RCX = MOV_64(RSI);
    RAX = MOV_8(RDX);
    OF, CF, SF, PF, ZF, RCX = AND_64(RCX, (64u) 255);
    OF, SF, PF, ZF, RCX = INC_64(RCX);
    Loop begin RCX;
    Label 1;
    [:u8 RDI], RDI = STOS_8(RAX, RDI);
    Loop end commit RCX, if RCX !=64u (64u) 0 goto 1;
    RAX = MOV_64(RDI)
    return RAX
  }
