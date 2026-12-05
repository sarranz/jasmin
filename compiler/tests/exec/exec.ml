open Execlib

let jasmin_bool b = Jasmin.Values.Vbool b

let () =
  let prog = load_file "basic.jazz" in
  exec prog [] "f" [];
  exec prog [] "ft" [];
  exec prog [ (Z.of_string "0x1000", Z.of_int 8) ] "mem" [];
  exec prog [ (Z.of_string "0x1000", Z.of_int 16) ] "mem1" [];
  exec prog [] "test_assert" [ jasmin_bool true ];
  exec prog [] "test_assert" [ jasmin_bool false ]

let () =
  let prog = load_file "../success/x86-64/clc-stc.jazz" in
  exec prog [] "test_stc" [];
  exec prog [] "test_clc" []

let () =
  let prog = load_file "poly1305.jazz" in
  exec prog
    [
      (Z.of_int 0x1200, Z.of_int 16);
      (Z.of_int 0x1100, Z.of_int 32);
      (Z.of_int 0x1000, Z.of_int 34);
    ]
    "test_poly1305" []

let () =
  let prog = load_file "return-undef.jazz" in
  exec prog [] "f" []

let () =
  let prog = load_file "cmoveptr.jazz" in
  exec prog [] "zero" [];
  exec prog [] "one" []

let () =
  let prog = load_file "../success/subroutines/x86-64/literal-argument.jazz" in
  exec prog [] "one" []

let () =
  let prog = load_file "for.jazz" in
  exec prog [] "test_for" [];
  exec prog [] "test_param" []

let () =
  let prog = load_file "inline-call.jazz" in
  exec prog [] "test" []

let () =
  let prog = load_file "../success/x86-64/lzcnt.jazz" in
  exec prog [] "foo" []

let () =
  let prog = load_file "../success/x86-64/test_parity.jazz" in
  exec prog [] "test_parity" []

let () =
  let prog = load_file "../success/x86-64/test_ptr_fn_inline.jazz" in
  exec prog [] "foo" []

let () =
  let prog = load_file "vpsxldq.jazz" in
  exec prog [ (Z.of_int 0x480, Z.of_int 64) ] "etest" []

let () =
  let prog = load_file "../success/x86-64/test_global_string_literal.jazz" in
  exec prog [] "main" []

let () =
  let prog = load_file "wide_rotation.jazz" in
  exec prog [] "main" []

let () =
  let prog = load_file "../success/common/literal-arrays.jazz" in
  let w z = Jasmin.(Values.Vword (U32, Conv.word_of_z U32 z)) in
  exec prog [] "test_string" [ w Z.zero ]

let () =
  let prog = load_file "stos.jazz" in
  let mem = [ (Z.of_int 0x1000, Z.of_int 16) ] in
  List.iter
    (fun f -> exec prog mem f [])
    [ "stos8"; "stos16"; "stos32"; "stos64"; "stos_twice" ]

let () =
  let prog = load_file "repeat.jazz" in
  List.iter
    (fun f -> exec prog [] f [])
    [
      "repeat_multi";
      "repeat_nested";
      "repeat_var";
      "repeat_count_once";
      "repeat_in_for";
      "repeat_if_while";
      "repeat_call";
      "repeat_zero_const";
      "repeat_zero_var";
      "repeat_zero_in_nonzero";
      "repeat_nonzero_in_zero";
      "repeat_inner_count_zero";
      "repeat_one_const";
      "repeat_one_var";
    ]

let () =
  let prog = load_file "rep_stos.jazz" in
  let mem = [ (Z.of_int 0x1000, Z.of_int 16) ] in
  List.iter
    (fun f -> exec prog mem f [])
    [
      "rep_stos8";
      "rep_stos16";
      "rep_stos32";
      "rep_stos64";
      "rep_stos_twice";
      "rep_stos_zero";
      "rep_stos_one";
      "rep_stos_zero_between";
    ]
