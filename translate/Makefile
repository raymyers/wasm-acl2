# Deterministic SpecTec -> ACL2 translation of WebAssembly 3.0.
# Run inside `nix develop ..` (provides ACL2, CERT and nix).
#
# Inputs: the IL il/wasm-3.0.il.sexp (with .decls, .fragments, .vars), the
# configs config/wasm-3.0.lsp and config/wasm-3.0-idiom.lsp, the records
# config/wasm-3.0-witness.lsp and config/wasm-3.0-admit.lsp, and the
# hand-written runtime rt/. Output: gen/wasm-3.0/ (not checked in), the book
# wasm3.lisp over one book per spec file, package W3T.
#
#   make il          regenerate il/wasm-3.0.* via Nix (pinned SpecTec)
#   make check-il    fail if the checked-in IL differs from a fresh regeneration
#   make gen         run the translator: il/ + config/ -> gen/wasm-3.0/
#   make check-gen   fail unless two fresh translator runs agree with gen/wasm-3.0/
#   make check       the gate: check-il, gen, check-gen, certify, the test
#                    books and the mode manifest
#   make modes       rewrite tests/sem-3.0/modes-3.0.lsp from the certified books
#   make admit       rewrite config/wasm-3.0-admit.lsp (slow: certifies with
#                    every attempt)
#   make spec-data   fetch the conformance data (Nix) into tests/spec/data-3.0
#   make spec        run spec-test-3 on the generated semantics (an hour)
#   make decode      decode every spec-test module with the generated parser (slow)
#   node tests/oracle/gen-numeric-vectors.mjs, gen-simd-vectors.mjs 3.0,
#   gen-typing-oracle.mjs: regenerate the oracle files of tests/sem-3.0

NIX  ?= nix
ACL2 ?= acl2
CERT ?= $(ACL2_SYSTEM_BOOKS)/build/cert.pl
JOBS ?= 4
SPEC := 3.0
PKG    := W3T
GEN    := gen/wasm-3.0
IL     := il/wasm-3.0.il.sexp
DECLS  := il/wasm-3.0.decls.lsp
CONFIG := config/wasm-3.0.lsp
BOOK   := wasm3
# ADMIT: the record of how each event is admitted (config/wasm-3.0-admit.lsp,
# written by `make admit`). With it the translator emits each event directly
# in the form that certifies; ADMIT= (empty) emits every event with its
# attempts (%TRY-GUARDED-T ...), which is slow and is how the record is made.
ADMIT ?= $(wildcard config/wasm-3.0-admit.lsp)
TARGET := (assign il2acl2-target (quote (:version "3.0" :pkg "$(PKG)" :il "$(IL)" :decls "$(DECLS)" :config "$(CONFIG)" :outdir "$(GEN)/" :book "$(BOOK)" :witness-file "config/wasm-3.0-witness.lsp" :fragments "il/wasm-3.0.fragments.lsp" :vars "il/wasm-3.0.vars.lsp" :idiom-config "config/wasm-3.0-idiom.lsp" $(if $(ADMIT),:admit "$(ADMIT)"))))
TESTS := tests/sem-3.0/t3-numerics-3.0 tests/sem-3.0/t3-simd-3.0 tests/sem-3.0/t3-builtins-3.0 tests/sem-3.0/t5-subtyping-3.0 tests/sem-3.0/t6-instr-typing-3.0 tests/sem-3.0/t0-modes-3.0

.PHONY: il check-il gen check-gen certify check clean translator spec-data spec modes decode admit

il:
	$(NIX) build ..#wasm3-il --no-link --print-out-paths > .il-out
	for k in il.sexp decls.lsp fragments.lsp vars.lsp; do install -m 644 "$$(cat .il-out)/wasm-3.0.$$k" il/wasm-3.0.$$k; done
	rm -f .il-out

check-il:
	$(NIX) build ..#wasm3-il --no-link --print-out-paths > .il-out
	for k in il.sexp decls.lsp fragments.lsp vars.lsp; do cmp "$$(cat .il-out)/wasm-3.0.$$k" il/wasm-3.0.$$k || exit 1; done
	rm -f .il-out
	@echo "IL is up to date and reproducible"

translator:
	$(CERT) --acl2 $(ACL2) -j $(JOBS) il2acl2/fty rt/builtins-3.0

# The translator writes into ./gen/wasm-3.0/ relative to translate/. A file
# whose text does not change is left alone, so that only the books that
# changed, and those after them, are certified again.
gen: translator
	rm -rf .gen-new && mkdir -p .gen-new/$(GEN) $(GEN)
	{ echo '$(subst "$(GEN)/",".gen-new/$(GEN)/",$(TARGET))'; echo '(include-book "rt/builtins-3.0")'; cat il2acl2/run.lsp; } | $(ACL2) > gen.log 2>&1 || (tail -40 gen.log; exit 1)
	@! grep -q "raw-lisp-error" gen.log || { grep -B2 -A4 "raw-lisp-error" gen.log | head -20; echo "gen: a raw Lisp error (e.g. an unreadable config); see gen.log"; exit 1; }
	@for f in $$(cd .gen-new/$(GEN) && ls); do cmp -s .gen-new/$(GEN)/$$f $(GEN)/$$f || cp .gen-new/$(GEN)/$$f $(GEN)/$$f; done
	@for f in $$(cd $(GEN) && ls *.lisp *.lsp *.acl2 2> /dev/null); do test -f .gen-new/$(GEN)/$$f || rm -f $(GEN)/$$f; done
	@rm -rf .gen-new
	@grep -A1 "il2acl2 FTY: " gen.log | head -2 || true
	@echo "$(GEN)/ regenerated (log: gen.log)"

# Two more translator runs from scratch must give the files of gen/wasm-3.0/.
check-gen: translator
	@set -e; for n in 1 2; do \
	  d=.check-gen-$$n; rm -rf $$d; mkdir -p $$d/$(GEN); \
	  { echo '$(subst "$(GEN)/","'$$d'/$(GEN)/",$(TARGET))'; echo '(include-book "rt/builtins-3.0")'; cat il2acl2/run.lsp; } | $(ACL2) > $$d/gen.log 2>&1 || { tail -40 $$d/gen.log; exit 1; }; \
	  test "$$(cd $$d/$(GEN) && ls)" = "$$(cd $(GEN) && ls *.lisp *.lsp *.acl2)" \
	    || { echo "file list of $(GEN)/ differs from a fresh run"; exit 1; }; \
	  for f in $$(cd $$d/$(GEN) && ls); do cmp $$d/$(GEN)/$$f $(GEN)/$$f; done; \
	done; rm -rf .check-gen-1 .check-gen-2
	@echo "$(GEN)/ is up to date and the translator is deterministic"

# Regenerate and certify the output, without the test books (the demo's
# Nix build: demo/extract includes the certified books).
certify: gen
	$(CERT) --acl2 $(ACL2) -j $(JOBS) $(GEN)/$(BOOK)

# The gate: the IL is the pinned spec's, the output is a deterministic
# function of it, it certifies, the test books agree with their oracles
# (V8 for numerics, SIMD and instruction typing), and every function has the
# defun-mode recorded in tests/sem-3.0/modes-3.0.lsp (t0-modes-3.0). The
# official suite is not part of it (an hour): make spec.
check: check-il gen check-gen
	$(CERT) --acl2 $(ACL2) -j $(JOBS) $(GEN)/$(BOOK) $(TESTS)
	@grep -h "T3 numerics (3.0)\|T3 SIMD (3.0)\|T3 builtins (3.0)\|T5 subtyping (3.0)\|T6 instruction typing (3.0)" tests/sem-3.0/*.cert.out
	@echo "$(GEN) certified: $$(cat $(GEN)/[0-9]_*.lisp | grep -c .) lines, $$(cat $(GEN)/[0-9]_*.lisp | grep -c '(DEFUN ') functions; stubs: $$(sed -n "/^; Stubs/,/^;$$/p" $(GEN)/$(BOOK).lisp | grep -c "^;   ")"

# Rewrite tests/sem-3.0/modes-3.0.lsp (the mode manifest that t0-modes-3.0
# checks) from freshly certified books. Run after an intended mode change.
modes:
	$(CERT) --acl2 $(ACL2) -j $(JOBS) $(GEN)/$(BOOK) tests/sem-3.0/modes-lib
	cd tests/sem-3.0 && $(ACL2) < modes-write-3.0.lsp > modes-write.log 2>&1 || { tail -30 modes-write.log; exit 1; }
	@grep -o "modes-3.0.lsp: .*" tests/sem-3.0/modes-write.log

# Rewrite config/wasm-3.0-admit.lsp: generate with the attempts (ADMIT=),
# certify, and write which alternative each event took. Then `make gen` again.
admit:
	$(MAKE) gen ADMIT=
	$(CERT) --acl2 $(ACL2) -j $(JOBS) $(GEN)/$(BOOK)
	$(ACL2) < il2acl2/admit-write.lsp > admit-write.log 2>&1 || { tail -30 admit-write.log; exit 1; }
	@grep -a "ADMIT " admit-write.log

# Conformance (not part of check: it takes long). The data is built by the
# flake from the pinned spec source; see tests/oracle/gen-spec-tests.mjs.
spec-data:
	$(NIX) build ..#wasm3-spec-tests --no-link --print-out-paths > .spec-out
	rm -rf tests/spec/data-3.0 && mkdir -p tests/spec/data-3.0
	cp $$(cat .spec-out)/* tests/spec/data-3.0/ && chmod -R u+w tests/spec/data-3.0
	rm -f .spec-out

# Each script runs in its own ACL2 session (SPEC_JOBS at a time, at most
# SPEC_TIMEOUT seconds each; an action has its own budget of steps and CPU
# seconds in t7-lib-3.0, so a slow command fails alone). Results in
# tests/spec/results-3.0/ (SUMMARY, TOTAL).
SPEC_JOBS ?= 8
SPEC_TIMEOUT ?= 3600
spec:
	$(CERT) --acl2 $(ACL2) tests/spec/t7-lib-3.0
	cd tests/spec && sh run-all-3.0.sh $(ACL2) $(SPEC_JOBS) $(SPEC_TIMEOUT)

# Decode run: every module of the converted spec-test-3 data through the
# generated binary parser, one ACL2 session per script; results in
# tests/spec/results/decode-3.0/ (TOTALS, MISSES, PER-SCRIPT). Needs
# `make spec-data` first. Not part of check.
decode:
	$(CERT) --acl2 $(ACL2) -j $(JOBS) $(GEN)/$(BOOK)
	sh tests/spec/decode/run-decode.sh $(ACL2) 3.0 $(SPEC_JOBS) $(SPEC_TIMEOUT)

clean:
	rm -rf .check-gen-1 .check-gen-2 .gen-new gen.log
	find . \( -name '*.cert' -o -name '*.cert.out' -o -name '*.port' \
	       -o -name '*.fasl' -o -name '*.lx64fsl' -o -name '*.dx64fsl' \
	       -o -name '*.cert.time' -o -name 'Makefile-tmp' \) -delete
