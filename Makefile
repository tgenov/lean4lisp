# Makefile -- lean4lisp developer entry points.
# All SBCL runs use --script (implies --no-userinit --no-sysinit), so local
# configuration such as Quicklisp cannot become a hidden dependency.

# A fixed heap size: SBCL defaults differ between distributions (Ubuntu runs
# out of heap while compiling the KC kernel with its default).
SBCL ?= sbcl --dynamic-space-size 4096

# Heap of the saved executable in MiB (make exe).  Build configuration only:
# the heap changes when a check stops with UNKNOWN [resource] (the heap budget
# is 1/4 and 1/2 of it, ADR-021), never a decided verdict.  Mathlib-sized
# inputs need more (full Mathlib: about 19 GB while reading), for example
# make exe EXE_HEAP=49152.
EXE_HEAP ?= 8192

.PHONY: all build test exe rules tcb-size traceability mutants clean fetch-arena arena kc-test kc-diff kc-bench kc-kernel-bench kc-reader-diff

all: test

build:
	$(SBCL) --script scripts/build.lisp lean4lisp

test:
	$(SBCL) --script scripts/test.lisp

exe:
	# The saved image keeps this heap size (Init needs more than 4 GiB).
	sbcl --dynamic-space-size $(EXE_HEAP) --script scripts/build-exe.lisp

rules: exe
	./build/lean4lisp rules

tcb-size:
	@scripts/tcb-size.sh

clean:
	rm -rf build

traceability:
	$(SBCL) --script scripts/traceability.lisp

mutants:
	python3 scripts/mutants.py

# Lean Kernel Arena corpus (corpus/ is gitignored; see doc/research/arena-corpus.md).
fetch-arena:
	scripts/fetch-arena.sh

# Run our checker over the arena corpus. Pass options with ARENA_ARGS,
# for example: make arena ARENA_ARGS="-j 4 tutorial/"
arena: exe
	python3 -I scripts/run-arena.py $(ARENA_ARGS)

# KC (doc/design/calculus.md): Lisp tests of the KC paths, then the level benchmark.
kc-test:
	L4L_TEST=kc $(SBCL) --script scripts/test.lisp
	$(SBCL) --script kc/test/level-bench.lisp 200 1

# Differential test: CL reference, Python reference, compiled path.
kc-diff:
	scripts/kc-diff.sh

kc-bench:
	$(SBCL) --script kc/test/level-bench.lisp 200 1

# CL kernel vs KC kernel (compiled and reference): verdict agreement and
# kernel time on the unit corpus and on the arena corpus (if present).
ARENA_DIR ?= corpus/arena
kc-kernel-bench:
	$(SBCL) --script kc/test/kernel-bench.lisp $(ARENA_DIR)

# CL reader vs KC reader (kernel/export.kc, ADR-024) on every file of the
# arena corpus: the same outcome and the same items.  Files up to 1 MB also
# on the reference interpreter.
kc-reader-diff:
	$(SBCL) --script kc/test/reader-diff.lisp $(ARENA_DIR)
