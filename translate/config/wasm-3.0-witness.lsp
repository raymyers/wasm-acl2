; The witnesses of the FTY types (il2acl2/fty.lisp, Witnesses): for each leaf
; type, each variant case with a :REQUIRE and each record with a :REQUIRE, a
; value of the type; and the leaf recognizers whose guards are verified.
; Kept by hand: a type the record does not cover stops the translator with
; :no-witness. FTY checks every entry when the output is certified.
(:witnesses (
 ((:LEAF "N") . 0)
 ((:LEAF "K") . 0)
 ((:LEAF "n") . 0)
 ((:LEAF "m") . 0)
 ((:LEAF "bit") . 0)
 ((:LEAF "byte") . 0)
 ((:LEAF "u8") . 0)
 ((:LEAF "u16") . 0)
 ((:LEAF "u31") . 0)
 ((:LEAF "u32") . 0)
 ((:LEAF "u64") . 0)
 ((:LEAF "s33") . 0)
 ((:LEAF "i32") . 0)
 ((:LEAF "i64") . 0)
 ((:LEAF "i128") . 0)
 ((:LEAF "exp") . 0)
 ((:LEAF "f32") . (:POS (:NORM 0 0)))
 ((:LEAF "f64") . (:POS (:NORM 0 0)))
 ((:LEAF "v128") . 0)
 ((:LEAF "char") . 0)
 ((:LEAF "name") . NIL)
 ((:LEAF "idx") . 0)
 ((:LEAF "laneidx") . 0)
 ((:LEAF "typeidx") . 0)
 ((:LEAF "funcidx") . 0)
 ((:LEAF "globalidx") . 0)
 ((:LEAF "tableidx") . 0)
 ((:LEAF "memidx") . 0)
 ((:LEAF "tagidx") . 0)
 ((:LEAF "elemidx") . 0)
 ((:LEAF "dataidx") . 0)
 ((:LEAF "labelidx") . 0)
 ((:LEAF "localidx") . 0)
 ((:LEAF "fieldidx") . 0)
 ((:LEAF "resulttype") . NIL)
 ((:CASE "COMPTYPE-P" "STRUCT") . (:STRUCT NIL))
 ((:CASE "RECTYPE-P" "REC") . (:REC NIL))
 ((:LEAF "sz") . 8)
 ((:LEAF "dim") . 1)
 ((:CASE "SHAPE-P" "%X%") . (:X (:I32) 4))
 ((:LEAF "M") . 1)
 ((:LEAF "ishape") . (:X (:I32) 4))
 ((:LEAF "bshape") . (:X (:I8) 16))
 ((:LEAF "addr") . 0)
 ((:LEAF "arrayaddr") . 0)
 ((:LEAF "exnaddr") . 0)
 ((:LEAF "dataaddr") . 0)
 ((:LEAF "elemaddr") . 0)
 ((:LEAF "funcaddr") . 0)
 ((:LEAF "globaladdr") . 0)
 ((:LEAF "memaddr") . 0)
 ((:LEAF "tableaddr") . 0)
 ((:LEAF "tagaddr") . 0)
 ((:LEAF "hostaddr") . 0)
 ((:LEAF "structaddr") . 0)
 ((:CASE "VAL-P" "CONST") . (:CONST (:I32) 0))
 ((:CASE "VAL-P" "VCONST") . (:VCONST (:V128) 0))
 ((:REC "frame") . (:%REC (:LOCALS) (:MODULE :%REC (:TYPES) (:TAGS) (:GLOBALS) (:MEMS) (:TABLES) (:FUNCS) (:DATAS) (:ELEMS) (:EXPORTS))))
 ((:CASE "INSTR-P" "TRY_TABLE") . (:TRY_TABLE (:_RESULT NIL) NIL NIL))
 ((:CASE "INSTR-P" "LOAD") . (:LOAD (:I32) NIL 0 (:%REC (:ALIGN . 0) (:OFFSET . 0))))
 ((:CASE "INSTR-P" "STORE") . (:STORE (:I32) NIL 0 (:%REC (:ALIGN . 0) (:OFFSET . 0))))
 ((:CASE "INSTR-P" "VLOAD") . (:VLOAD (:V128) NIL 0 (:%REC (:ALIGN . 0) (:OFFSET . 0))))
 ((:CASE "INSTR-P" "CONST") . (:CONST (:I32) 0))
 ((:CASE "INSTR-P" "UNOP") . (:UNOP (:I32) (:CLZ)))
 ((:CASE "INSTR-P" "BINOP") . (:BINOP (:I32) (:ADD)))
 ((:CASE "INSTR-P" "TESTOP") . (:TESTOP (:I32) (:EQZ)))
 ((:CASE "INSTR-P" "RELOP") . (:RELOP (:I32) (:EQ)))
 ((:CASE "INSTR-P" "CVTOP") . (:CVTOP (:I32) (:I64) (:WRAP)))
 ((:CASE "INSTR-P" "VCONST") . (:VCONST (:V128) 0))
 ((:CASE "INSTR-P" "VUNOP") . (:VUNOP (:X (:I32) 4) (:ABS)))
 ((:CASE "INSTR-P" "VBINOP") . (:VBINOP (:X (:I32) 4) (:ADD)))
 ((:CASE "INSTR-P" "VTERNOP") . (:VTERNOP (:X (:I32) 4) (:RELAXED_LANESELECT)))
 ((:CASE "INSTR-P" "VTESTOP") . (:VTESTOP (:X (:I32) 4) (:ALL_TRUE)))
 ((:CASE "INSTR-P" "VRELOP") . (:VRELOP (:X (:I32) 4) (:EQ)))
 ((:CASE "INSTR-P" "VSHIFTOP") . (:VSHIFTOP (:X (:I32) 4) (:SHL)))
 ((:CASE "INSTR-P" "VSWIZZLOP") . (:VSWIZZLOP (:X (:I8) 16) (:SWIZZLE)))
 ((:CASE "INSTR-P" "VSHUFFLE") . (:VSHUFFLE (:X (:I8) 16) (0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)))
 ((:CASE "INSTR-P" "VEXTUNOP") . (:VEXTUNOP (:X (:I32) 4) (:X (:I16) 8) (:EXTADD_PAIRWISE (:U))))
 ((:CASE "INSTR-P" "VEXTBINOP") . (:VEXTBINOP (:X (:I32) 4) (:X (:I16) 8) (:EXTMUL (:LOW) (:U))))
 ((:CASE "INSTR-P" "VEXTTERNOP") . (:VEXTTERNOP (:X (:I32) 4) (:X (:I8) 16) (:RELAXED_DOT_ADDS)))
 ((:CASE "INSTR-P" "VNARROW") . (:VNARROW (:X (:I8) 16) (:X (:I16) 8) (:U)))
 ((:CASE "INSTR-P" "VCVTOP") . (:VCVTOP (:X (:I32) 4) (:X (:F32) 4) (:TRUNC_SAT (:U) NIL)))
 ((:CASE "INSTR-P" "VEXTRACT_LANE") . (:VEXTRACT_LANE (:X (:I32) 4) NIL 0))
 ((:LEAF "expr") . NIL)
 ((:CASE "MODULE-P" "MODULE") . (:MODULE NIL NIL NIL NIL NIL NIL NIL NIL NIL NIL NIL))
 ((:CASE "OKTYPENAT-P" "OK") . (:OK 0))
 ((:LEAF "relaxed2") . 0)
 ((:LEAF "relaxed4") . 0)
 ((:CASE "NUM-P" "CONST") . (:CONST (:I32) 0))
 ((:CASE "VEC-P" "VCONST") . (:VCONST (:V128) 0))
 ((:CASE "HOSTFUNC-P" "_HOSTFUNC") . (:_HOSTFUNC ""))
 ((:CASE "FUNCCODE-P" "_HOSTFUNC") . (:_HOSTFUNC ""))
 ((:CASE "PACKVAL-P" "PACK") . (:PACK (:I8) 0))
 ((:CASE "FIELDVAL-P" "CONST") . (:CONST (:I32) 0))
 ((:CASE "FIELDVAL-P" "VCONST") . (:VCONST (:V128) 0))
 ((:CASE "FIELDVAL-P" "PACK") . (:PACK (:I8) 0))
 ((:LEAF "castop") . (NIL NIL))
 ((:LEAF "memidxop") . (0 (:%REC (:ALIGN . 0) (:OFFSET . 0))))
 ((:LEAF "startopt") . NIL)
 ((:LEAF "code") . (NIL NIL))
 ((:LEAF "nopt") . NIL)
) :compliant (
 "N^U-P"
 "K-P"
 "N-P"
 "M-P"
 "BIT-P"
 "BYTE-P"
 "EXP-P"
 "CHAR-P"
 "NAME-P"
 "SZ-P"
 "DIM-P"
 "M^U-P"
 "ISHAPE-P"
 "BSHAPE-P"
 "ADDR-P"
 "ARRAYADDR-P"
 "EXNADDR-P"
 "DATAADDR-P"
 "ELEMADDR-P"
 "FUNCADDR-P"
 "GLOBALADDR-P"
 "MEMADDR-P"
 "TABLEADDR-P"
 "TAGADDR-P"
 "HOSTADDR-P"
 "STRUCTADDR-P"
 "RELAXED2-P"
 "RELAXED4-P"
 "CASTOP-P"
))
