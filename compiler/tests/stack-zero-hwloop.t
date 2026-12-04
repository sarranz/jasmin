The hwloop stack zeroization strategy overwrites the used stack with one
`rep stos` instruction. A value returned in RAX is saved in R8 around the
zeroization and restored afterwards; if RAX is not a result of the function,
it is not read, only overwritten.

With the default clear step (the alignment of the stack, here 4 bytes).

  $ ../jasminc -arch x86-64 -system linux -stack-zero=hwloop \
  >   success/x86-64/stack_zero_hwloop.jazz -o att.s
  $ awk '/^main:$/ { p = 1 } p; /^\tret$/ { p = 0 }' att.s
  main:
  	movq	%rsp, %rsi
  	leaq	-16(%rsp), %rsp
  	andq	$-4, %rsp
  	movl	%edi, (%rsp)
  	movl	%edi, 4(%rsp)
  	movl	(%rsp), %eax
  	addl	4(%rsp), %eax
  	movq	%rsi, %rsp
  	movq	%rsp, %rsi
  	movq	%rax, %r8
  	andq	$-4, %rsp
  	subq	$16, %rsp
  	movq	%rsp, %rdi
  	movq	$4, %rcx
  	movq	$0, %rax
  	rep stosl
  	movq	%r8, %rax
  	movq	%rsi, %rsp
  	ret

With an explicit clear step.

  $ ../jasminc -arch x86-64 -system linux -stack-zero=hwloop \
  >   -stack-zero-size=u64 success/x86-64/stack_zero_hwloop.jazz -o att64.s
  $ awk '/^main:$/ { p = 1 } p; /^\tret$/ { p = 0 }' att64.s
  main:
  	movq	%rsp, %rsi
  	leaq	-16(%rsp), %rsp
  	andq	$-8, %rsp
  	movl	%edi, (%rsp)
  	movl	%edi, 4(%rsp)
  	movl	(%rsp), %eax
  	addl	4(%rsp), %eax
  	movq	%rsi, %rsp
  	movq	%rsp, %rsi
  	movq	%rax, %r8
  	andq	$-8, %rsp
  	subq	$16, %rsp
  	movq	%rsp, %rdi
  	movq	$2, %rcx
  	movq	$0, %rax
  	rep stosq
  	movq	%r8, %rax
  	movq	%rsi, %rsp
  	ret

A function without results: RAX is not read (it may be undefined), neither R8
nor the save and restore moves are used, and RAX is clobbered.

  $ ../jasminc -arch x86-64 -system linux -stack-zero=hwloop \
  >   success/x86-64/stack_zero_hwloop_results.jazz -o res.s
  $ awk '/^noresult:$/ { p = 1 } p; /^\tret$/ { p = 0 }' res.s
  noresult:
  	movq	%rsp, %rsi
  	leaq	-16(%rsp), %rsp
  	andq	$-4, %rsp
  	movl	$1, (%rsp)
  	movl	$2, 4(%rsp)
  	movl	(%rsp), %eax
  	addl	4(%rsp), %eax
  	movl	%eax, (%rdi)
  	movq	%rsi, %rsp
  	movq	%rsp, %rsi
  	andq	$-4, %rsp
  	subq	$16, %rsp
  	movq	%rsp, %rdi
  	movq	$4, %rcx
  	movq	$0, %rax
  	rep stosl
  	movq	%rsi, %rsp
  	ret

A function with two results (RAX and RDX): RAX is still saved and restored.

  $ awk '/^tworesults:$/ { p = 1 } p; /^\tret$/ { p = 0 }' res.s
  tworesults:
  	movq	%rsp, %r10
  	leaq	-16(%rsp), %rsp
  	andq	$-4, %rsp
  	movl	%edi, (%rsp)
  	movl	%edi, 4(%rsp)
  	movl	(%rsp), %eax
  	movl	4(%rsp), %edx
  	addl	%edx, %eax
  	movq	%r10, %rsp
  	movq	%rsp, %rsi
  	movq	%rax, %r8
  	andq	$-4, %rsp
  	subq	$16, %rsp
  	movq	%rsp, %rdi
  	movq	$4, %rcx
  	movq	$0, %rax
  	rep stosl
  	movq	%r8, %rax
  	movq	%rsi, %rsp
  	ret

The clear step cannot be larger than a word.

  $ ../jasminc -arch x86-64 -system linux -stack-zero=hwloop \
  >   -stack-zero-size=u128 success/x86-64/stack_zero_hwloop.jazz -o err.s
  "success/x86-64/stack_zero_hwloop.jazz", line 1 (0) to line 9 (1):
  compilation error in function main:
  stack zeroization: The clear step of the hwloop strategy must be at most u64
  [1]

The strategy is only available on x86.

  $ ../jasminc -arch cortex-m4 -stack-zero=hwloop \
  >   success/x86-64/stack_zero_hwloop.jazz -o err.s
  warning: support of the ARM M-profile architectures is experimental
  "success/x86-64/stack_zero_hwloop.jazz", line 1 (0) to line 9 (1):
  compilation error in function main:
  stack zeroization: Strategy "hwloop" is not supported in ARMv7
  [1]
