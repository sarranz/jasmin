# Stack zeroization

The stack zeroization pass overwrites the stack frame of an export function
with zeros before it returns. The strategy is selected for every export
function with the annotation `#[stackzero=<strategy>]`, or for all of them with
the compiler option `-stack-zero=<strategy>`; the annotation takes precedence.
The size of one overwriting step is selected with `#[stackzerosize=<size>]` or
`-stack-zero-size=<size>`; by default it is the alignment of the stack frame.

The strategies are:

- `loop`: a loop whose body is a single store;
- `loopSCT`: as `loop`, followed by an `lfence` instruction (x86 only);
- `unrolled`: a sequence of stores, without a loop;
- `hwloop`: a hardware loop around a single store. On x86 this is a `rep stos`
  instruction. The size of the clear step must be at most `u64`. It is only
  available on x86.

TODO
