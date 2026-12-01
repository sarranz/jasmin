The STOS instructions are printed without operands: their operands are
implicit in the assembly. The mnemonic for the doubleword access depends on
the assembly syntax.

AT&T syntax.

  $ ../jasminc -arch x86-64 -system linux success/x86-64/stos.jazz -o att.s
  $ awk '/^stos[0-9]+:$/ { p = 1 } p; /^\tret$/ { p = 0 }' att.s
  stos64:
  	movq	%rsi, %rax
  	stosq
  	movq	%rdi, %rax
  	ret
  stos32:
  	movl	%esi, %eax
  	stosl
  	movq	%rdi, %rax
  	ret
  stos16:
  	movw	%si, %ax
  	stosw
  	movq	%rdi, %rax
  	ret
  stos8:
  	movb	%sil, %al
  	stosb
  	movq	%rdi, %rax
  	ret

Intel syntax.

  $ ../jasminc -arch x86-64 -system linux -intel success/x86-64/stos.jazz -o intel.s
  $ awk '/^stos[0-9]+:$/ { p = 1 } p; /^\tret$/ { p = 0 }' intel.s
  stos64:
  	mov 	rax, rsi
  	stosq
  	mov 	rax, rdi
  	ret
  stos32:
  	mov 	eax, esi
  	stosd
  	mov 	rax, rdi
  	ret
  stos16:
  	mov 	ax, si
  	stosw
  	mov 	rax, rdi
  	ret
  stos8:
  	mov 	al, sil
  	stosb
  	mov 	rax, rdi
  	ret
