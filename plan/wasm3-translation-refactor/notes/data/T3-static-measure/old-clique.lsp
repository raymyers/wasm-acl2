(ACL2::WITH-PROVER-STEP-LIMIT 2000000
(MUTUAL-RECURSION
  (DEFUN STEP/SEARCH21^X (%K %LO %HI %T6 %T9 Z %A0)
   (DECLARE (XARGS :RULER-EXTENDERS :ALL :HINTS (("Goal" :IN-THEORY (UNION-THEORIES (THEORY 'ACL2::GROUND-ZERO) '(WRT::%OM-O< WRT::%OM-O-P WRT::%OM3-O< WRT::%OM3-O-P (:TYPE-PRESCRIPTION WRT::%SIZE) ))))))
   (DECLARE (IGNORABLE %K %LO %HI %T6 %T9 Z %A0))
   (DECLARE (XARGS :MEASURE (%OM3 (%SIZE (NTH 2 %A0))
                                  (%SIZE (LIST %A0))
                                  (1+ (NFIX (- (1+ %K) %LO))))))
   (IF
    (AND (NATP %K)
         (NATP %LO)
         (NATP %HI)
         (<= %LO %K)
         (<= %K %HI))
    (OR
     (LET ((%T10 %K))
      (DECLARE (IGNORABLE %T10))
      (LET* ((%T11 (TAKE %T10 %T6)))
       (DECLARE (IGNORABLE %T11))
       (AND
        (TRUE-LISTP %T11)
        (LET* ((%T12 (STEP/MATCH13 %T11)))
         (DECLARE (IGNORABLE %T12))
         (AND
          %T12
          (LET* ((VAL-STAR (CAR (CAR %T12)))
                 (%T15 (TAKE (- (+ 1 %T9) %T10)
                             (NTHCDR %T10 %T6))))
           (DECLARE (IGNORABLE VAL-STAR %T15))
           (AND
            (TRUE-LISTP %T15)
            (LET* ((INSTR-STAR %T15)
                   (%T16 (NTHCDR (+ 1 %T9) %T6)))
             (DECLARE (IGNORABLE INSTR-STAR %T16))
             (AND
              (TRUE-LISTP %T16)
              (LET* ((INSTR_1-STAR %T16))
               (DECLARE (IGNORABLE INSTR_1-STAR))
               (AND
                (OR (NOT (EQUAL VAL-STAR NIL))
                    (NOT (EQUAL INSTR_1-STAR NIL)))
                (OR (< (%SIZE (NTH 2 (LIST :|%;%| Z INSTR-STAR)))
                       (%SIZE (NTH 2 %A0)))
                    (AND (EQUAL (%SIZE (NTH 2 (LIST :|%;%| Z INSTR-STAR)))
                                (%SIZE (NTH 2 %A0)))
                         (< (%SIZE (LIST (LIST :|%;%| Z INSTR-STAR)))
                            (%SIZE (LIST %A0)))))
                (LET* ((%T17 (STEP^X (LIST :|%;%| Z INSTR-STAR))))
                 (DECLARE (IGNORABLE %T17))
                 (AND
                  %T17
                  (LET* ((%T18 (CAR %T17)))
                   (DECLARE (IGNORABLE %T18))
                   (CASE-MATCH %T18
                    ((:|%;%| Z-PRIME INSTR-PRIME-STAR)
                     (AND
                      (TRUE-LISTP INSTR-PRIME-STAR)
                      (LIST
                       (%RULE
                        "Step/ctxt-instrs"
                        (LIST
                           :|%;%| Z-PRIME
                           (APPEND (STEP/ITER20 VAL-STAR)
                                   (APPEND INSTR-PRIME-STAR
                                           INSTR_1-STAR))))))))))))))))))))))
     (STEP/SEARCH21^X (1- %K)
                    %LO %HI %T6 %T9 Z %A0))
    NIL))
  (DEFUN STEP/R-CTXT-INSTRS^X (%A0)
   (DECLARE (XARGS :RULER-EXTENDERS :ALL :HINTS (("Goal" :IN-THEORY (UNION-THEORIES (THEORY 'ACL2::GROUND-ZERO) '(WRT::%OM-O< WRT::%OM-O-P WRT::%OM3-O< WRT::%OM3-O-P (:TYPE-PRESCRIPTION WRT::%SIZE) ))))))
    (DECLARE (IGNORABLE %A0))
        (DECLARE (XARGS :MEASURE (%OM3 (%SIZE (NTH 2 %A0))
                                   (1+ (%SIZE (LIST %A0)))
                                   0)))
    (CASE-MATCH %A0
      ((:|%;%| Z %T6)
       (AND (TRUE-LISTP %T6)
            (LET* ((%T9 (STEP/PREFIX7 %T6)))
              (DECLARE (IGNORABLE %T9))
              (AND (< %T9 (ACL2::LEN %T6))
                   (STEP/SEARCH21^X %T9 0 %T9 %T6 %T9 Z %A0)))))))
  (DEFUN STEP/R-CTXT-LABEL^X (%A0)
   (DECLARE (XARGS :RULER-EXTENDERS :ALL :HINTS (("Goal" :IN-THEORY (UNION-THEORIES (THEORY 'ACL2::GROUND-ZERO) '(WRT::%OM-O< WRT::%OM-O-P WRT::%OM3-O< WRT::%OM3-O-P (:TYPE-PRESCRIPTION WRT::%SIZE) ))))))
   (DECLARE (IGNORABLE %A0))
      (DECLARE (XARGS :MEASURE (%OM3 (%SIZE (NTH 2 %A0))
                                  (1+ (%SIZE (LIST %A0)))
                                  0)))
   (CASE-MATCH %A0
    ((:|%;%| Z
             ((:LABEL_%{%}% N INSTR_0-STAR INSTR-STAR)))
     (AND
      (TRUE-LISTP INSTR_0-STAR)
      (TRUE-LISTP INSTR-STAR)
      (OR (< (%SIZE (NTH 2 (LIST :|%;%| Z INSTR-STAR)))
             (%SIZE (NTH 2 %A0)))
          (AND (EQUAL (%SIZE (NTH 2 (LIST :|%;%| Z INSTR-STAR)))
                      (%SIZE (NTH 2 %A0)))
               (< (%SIZE (LIST (LIST :|%;%| Z INSTR-STAR)))
                  (%SIZE (LIST %A0)))))
      (LET* ((%T26 (STEP^X (LIST :|%;%| Z INSTR-STAR))))
       (DECLARE (IGNORABLE %T26))
       (AND
        %T26
        (LET* ((%T27 (CAR %T26)))
         (DECLARE (IGNORABLE %T27))
         (CASE-MATCH %T27
          ((:|%;%| Z-PRIME INSTR-PRIME-STAR)
           (AND
               (TRUE-LISTP INSTR-PRIME-STAR)
               (LIST (%RULE "Step/ctxt-label"
                            (LIST :|%;%| Z-PRIME
                                  (LIST (LIST :LABEL_%{%}% N INSTR_0-STAR
                                              INSTR-PRIME-STAR)))))))))))))))
  (DEFUN STEP/R-CTXT-HANDLER^X (%A0)
   (DECLARE (XARGS :RULER-EXTENDERS :ALL :HINTS (("Goal" :IN-THEORY (UNION-THEORIES (THEORY 'ACL2::GROUND-ZERO) '(WRT::%OM-O< WRT::%OM-O-P WRT::%OM3-O< WRT::%OM3-O-P (:TYPE-PRESCRIPTION WRT::%SIZE) ))))))
   (DECLARE (IGNORABLE %A0))
      (DECLARE (XARGS :MEASURE (%OM3 (%SIZE (NTH 2 %A0))
                                  (1+ (%SIZE (LIST %A0)))
                                  0)))
   (CASE-MATCH %A0
    ((:|%;%| Z
             ((:HANDLER_%{%}% N CATCH-STAR INSTR-STAR)))
     (AND
      (TRUE-LISTP CATCH-STAR)
      (TRUE-LISTP INSTR-STAR)
      (OR (< (%SIZE (NTH 2 (LIST :|%;%| Z INSTR-STAR)))
             (%SIZE (NTH 2 %A0)))
          (AND (EQUAL (%SIZE (NTH 2 (LIST :|%;%| Z INSTR-STAR)))
                      (%SIZE (NTH 2 %A0)))
               (< (%SIZE (LIST (LIST :|%;%| Z INSTR-STAR)))
                  (%SIZE (LIST %A0)))))
      (LET* ((%T33 (STEP^X (LIST :|%;%| Z INSTR-STAR))))
       (DECLARE (IGNORABLE %T33))
       (AND
        %T33
        (LET* ((%T34 (CAR %T33)))
         (DECLARE (IGNORABLE %T34))
         (CASE-MATCH %T34
          ((:|%;%| Z-PRIME INSTR-PRIME-STAR)
           (AND
               (TRUE-LISTP INSTR-PRIME-STAR)
               (LIST (%RULE "Step/ctxt-handler"
                            (LIST :|%;%| Z-PRIME
                                  (LIST (LIST :HANDLER_%{%}% N CATCH-STAR
                                              INSTR-PRIME-STAR)))))))))))))))
  (DEFUN STEP/R-CTXT-FRAME^X (%A0)
   (DECLARE (XARGS :RULER-EXTENDERS :ALL :HINTS (("Goal" :IN-THEORY (UNION-THEORIES (THEORY 'ACL2::GROUND-ZERO) '(WRT::%OM-O< WRT::%OM-O-P WRT::%OM3-O< WRT::%OM3-O-P (:TYPE-PRESCRIPTION WRT::%SIZE) ))))))
   (DECLARE (IGNORABLE %A0))
      (DECLARE (XARGS :MEASURE (%OM3 (%SIZE (NTH 2 %A0))
                                  (1+ (%SIZE (LIST %A0)))
                                  0)))
   (CASE-MATCH %A0
    ((:|%;%| (:|%;%| S F)
             ((:FRAME_%{%}% N F-PRIME INSTR-STAR)))
     (AND
      (TRUE-LISTP INSTR-STAR)
      (OR (< (%SIZE (NTH 2
                         (LIST :|%;%| (LIST :|%;%| S F-PRIME)
                               INSTR-STAR)))
             (%SIZE (NTH 2 %A0)))
          (AND (EQUAL (%SIZE (NTH 2
                                  (LIST :|%;%| (LIST :|%;%| S F-PRIME)
                                        INSTR-STAR)))
                      (%SIZE (NTH 2 %A0)))
               (< (%SIZE (LIST (LIST :|%;%| (LIST :|%;%| S F-PRIME)
                                     INSTR-STAR)))
                  (%SIZE (LIST %A0)))))
      (LET* ((%T40 (STEP^X (LIST :|%;%| (LIST :|%;%| S F-PRIME)
                               INSTR-STAR))))
       (DECLARE (IGNORABLE %T40))
       (AND
        %T40
        (LET* ((%T41 (CAR %T40)))
         (DECLARE (IGNORABLE %T41))
         (CASE-MATCH %T41
          ((:|%;%| (:|%;%| S-PRIME F-PRIME-PRIME)
                   INSTR-PRIME-STAR)
           (AND
               (TRUE-LISTP INSTR-PRIME-STAR)
               (LIST (%RULE "Step/ctxt-frame"
                            (LIST :|%;%| (LIST :|%;%| S-PRIME F)
                                  (LIST (LIST :FRAME_%{%}% N F-PRIME-PRIME
                                              INSTR-PRIME-STAR)))))))))))))))
  (DEFUN STEP^X (%A0)
   (DECLARE (XARGS :RULER-EXTENDERS :ALL :HINTS (("Goal" :IN-THEORY (UNION-THEORIES (THEORY 'ACL2::GROUND-ZERO) '(WRT::%OM-O< WRT::%OM-O-P WRT::%OM3-O< WRT::%OM3-O-P (:TYPE-PRESCRIPTION WRT::%SIZE) ))))))
    (DECLARE (IGNORABLE %A0))
        (DECLARE (XARGS :MEASURE (%OM3 (%SIZE (NTH 2 %A0))
                                   (1+ (%SIZE (LIST %A0)))
                                   1)))
    (OR (STEP/R-PURE %A0)
        (STEP/R-READ %A0)
        (STEP/R-CTXT-INSTRS^X %A0)
        (STEP/R-CTXT-LABEL^X %A0)
        (STEP/R-CTXT-HANDLER^X %A0)
        (STEP/R-CTXT-FRAME^X %A0)
        (STEP/R-CALL_REF-NULL %A0)
        (STEP/R-CALL_REF-FUNC %A0)
        (STEP/R-CALL_REF-HOSTFUNC-RES %A0)
        (STEP/R-CALL_REF-HOSTFUNC-DIV %A0)
        (STEP/R-THROW %A0)
        (STEP/R-LOCAL.SET %A0)
        (STEP/R-GLOBAL.SET %A0)
        (STEP/R-TABLE.SET-OOB %A0)
        (STEP/R-TABLE.SET-VAL %A0)
        (STEP/R-TABLE.GROW-SUCCEED %A0)
        (STEP/R-TABLE.GROW-FAIL %A0)
        (STEP/R-ELEM.DROP %A0)
        (STEP/R-STORE-NUM-OOB %A0)
        (STEP/R-STORE-NUM-VAL %A0)
        (STEP/R-STORE-PACK-OOB %A0)
        (STEP/R-STORE-PACK-VAL %A0)
        (STEP/R-VSTORE-OOB %A0)
        (STEP/R-VSTORE-VAL %A0)
        (STEP/R-VSTORE_LANE-OOB %A0)
        (STEP/R-VSTORE_LANE-VAL %A0)
        (STEP/R-MEMORY.GROW-SUCCEED %A0)
        (STEP/R-MEMORY.GROW-FAIL %A0)
        (STEP/R-DATA.DROP %A0)
        (STEP/R-STRUCT.NEW %A0)
        (STEP/R-STRUCT.SET-NULL %A0)
        (STEP/R-STRUCT.SET-STRUCT %A0)
        (STEP/R-ARRAY.NEW_FIXED %A0)
        (STEP/R-ARRAY.SET-NULL %A0)
        (STEP/R-ARRAY.SET-OOB %A0)
        (STEP/R-ARRAY.SET-ARRAY %A0)))))
