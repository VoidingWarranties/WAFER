;; SPDX-License-Identifier: Apache-2.0
;; The only external operation is a tree / return-stack access.
;; Inputs are immutable trees. The controller reads the resulting tree
;; only after a normal halt. See TreeControl.v for the program table.
(module
  (import "wafer" "store" (func $store (param i32) (result i32)))
  (memory 1 1)
  (func (export "prepare") (result i32)
    (local $pc i32)
    (loop $run
      local.get $pc
      local.get $pc
      i32.load8_u offset=256
      call $store
      i32.add
      i32.load8_u
      local.tee $pc
      br_if $run)
    i32.const 0)
  ;; Next pc, selected by the result bit or saved continuation.
  (data (i32.const 0)
    "\02\02\04\06\08\0a\0c\0e\10\12\14\16\18\1a\1c\1e"
    "\60\60\60\60\02\02\02\02\20\20\20\20\20\20\20\20"
    "\22\22\24\24\02\02\60\60\60\60\2c\2c\02\02\30\30"
    "\60\60\34\34\36\36\38\38\02\02\3c\3c\02\02\40\40"
    "\34\34\44\46\02\02\02\02\00\00\00\00\00\00\00\00"
    "\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00"
    "\00\26\28\2a\32\3a\42\2e\3e")
  ;; Storage commands at the even pc values.
  (data (i32.const 256)
    "\80\00\0b\00\0b\00\0b\00\0b\00\0b\00\0b\00\0b\00"
    "\00\00\01\00\81\00\82\00\83\00\84\00\85\00\86\00"
    "\09\00\04\00\05\00\07\00\08\00\06\00\87\00\05\00"
    "\0a\00\05\00\06\00\0a\00\05\00\06\00\88\00\03\00"
    "\07\00\00\00\07\00\08\00\00\00\00\00\00\00\00\00"
    "\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00"
    "\0c"))
