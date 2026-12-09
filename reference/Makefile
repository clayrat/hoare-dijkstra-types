OCAMLFIND ?= ocamlfind
GENERATED := ../extraction/generated
# The native reference of lecture 9 and its translation into SMT-LIB,
# compiled from the submodule as they are: never copied, never edited,
# never built in place.
LIQUID := ../vendor/liquid-refinement-types/reference
SOLVERS ?= z3 cvc5

.PHONY: all extract native bridge test difftest smt clean
all: test

# Run from the top-level Makefile, the extract is ready (EXTRACTED=1), and
# for test and smt the native reference and the bridge are built once,
# before both (REFERENCE_BUILT=1), so that two sub-makes asked for together
# do not compile the same files at the same time; run here, they are built
# first.
ifeq ($(EXTRACTED),)
PREPARE := extract
endif
ifeq ($(REFERENCE_BUILT),)
BRIDGE := bridge
endif

extract:
	$(MAKE) -C ../extraction extract

# The native reference is self-contained: it is compiled first, on its
# own, into _build/native, where the extract is never visible, so that a
# use of anything of the extract would fail to compile.  It is
# native_std.ml, native_anf.ml, native_while.ml, native_translate.ml,
# native_vc.ml, native_oracle.ml and native_heap.ml, in this order, over
# the native reference of lecture 9 (liquid_native.ml: the logic and the
# solver), with smt.ml of lecture 9,
# the translation of its obligations into SMT-LIB; both come from the
# submodule and are compiled into _build/native, the submodule untouched.
# bridge.ml, harness.ml, diff.ml and smtcheck.ml see both, examples.ml
# the extract only; hoare.ml, the extract, is copied into _build and
# compiled there as it is.  Every file is compiled with every warning an
# error except fragile matches (4), type-directed disambiguation (40-42),
# an open shadowing a name (44, 45) and missing interfaces (70); a
# sequence and a format string are checked strictly.
WARNINGS := -w +A-4-40-41-42-44-45-70 -warn-error +A -strict-sequence -strict-formats
OCAMLC := $(OCAMLFIND) ocamlc -package zarith
NATIVE := _build/native
OURS := native_std native_anf native_while native_translate native_vc native_oracle native_heap
# Shared by diff.ml and smtcheck.ml, in this order: the bridge, the
# examples, and the frame of the checks with the printers of native
# values (harness.ml, over smt.ml of lecture 9).
SHARED := bridge examples harness
LINKED := _build/hoare.cmo $(NATIVE)/liquid_native.cmo $(NATIVE)/smt.cmo $(OURS:%=$(NATIVE)/%.cmo) $(SHARED:%=_build/%.cmo)

native:
	mkdir -p $(NATIVE)
	$(OCAMLC) $(WARNINGS) -c -o $(NATIVE)/liquid_native $(LIQUID)/liquid_native.ml
	$(OCAMLC) $(WARNINGS) -I $(NATIVE) -c -o $(NATIVE)/smt $(LIQUID)/smt.ml
	for m in $(OURS); do $(OCAMLC) $(WARNINGS) -I $(NATIVE) -c -o $(NATIVE)/$$m $$m.ml || exit 1; done

bridge: native $(PREPARE)
	cp $(GENERATED)/hoare.ml $(GENERATED)/hoare.mli _build/
	cd _build && $(OCAMLC) -w -a -c hoare.mli hoare.ml
	for m in $(SHARED); do $(OCAMLC) $(WARNINGS) -I _build -I $(NATIVE) -c -o _build/$$m $$m.ml || exit 1; done

# make test: the differential test against the extract.  The printer,
# the reader and the runs of smt.ml are tested by lecture 9 (its
# smttest.ml), where smt.ml lives.
test: difftest

difftest: $(BRIDGE)
	$(OCAMLC) $(WARNINGS) -I _build -I $(NATIVE) -c -o _build/diff diff.ml
	$(OCAMLC) -linkpkg $(LINKED) _build/diff.cmo -o _build/diff
	_build/diff

# The comparison with the SMT solvers in SOLVERS that are installed (the
# executables may be set by Z3=... and CVC5=...), optional: not a part of
# make test.  The SMT-LIB scripts are kept in _build/smt.
smt: $(BRIDGE)
	$(OCAMLC) $(WARNINGS) -I _build -I $(NATIVE) -c -o _build/smtcheck smtcheck.ml
	$(OCAMLC) -linkpkg $(LINKED) _build/smtcheck.cmo -o _build/smtcheck
	cd _build && SOLVERS="$(SOLVERS)" ./smtcheck

clean:
	rm -rf _build
