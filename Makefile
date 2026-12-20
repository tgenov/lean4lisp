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

.PHONY: all build test comprehension-test exe rules tcb-size traceability mutants clean fetch-arena arena kc-test kc-c kc-rs kc-rt kc-rt-rustc kc-vm kc-c-san kc-diff kc-diff-rs kc-diff-rt kc-diff-vm limit-ladder recursion-audit nesting-floor kc-bench kc-kernel-bench kc-reader-diff meta-audit meta-export-lean meta-proofs-lean meta-self-verify meta-trace meta-mutate meta-opt-bench ndjson-fast gpu census port-plan-test no-trusted-prelude-test dist-certifier

all: test

build:
	$(SBCL) --script scripts/build.lisp lean4lisp

test:
	$(SBCL) --script scripts/test.lisp

comprehension-test: exe
	python3 -I scripts/test-comprehension.py

exe: kc-c kc-native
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

meta-audit:
	$(SBCL) --script scripts/meta-audit.lisp

meta-export-lean:
	$(SBCL) --script scripts/meta-export-lean.lisp build/KCModel.lean

LEAN_TOOLCHAIN ?= leanprover/lean4:v4.36.0
LEAN_CMD := LEAN_PATH=build elan run $(LEAN_TOOLCHAIN) lean
KC_SRCS := $(wildcard kernel/*.kc)

build/KCBase.lean: scripts/meta-export-lean.lisp $(KC_SRCS)
	mkdir -p build
	$(SBCL) --script scripts/meta-export-lean.lisp --kc-base $@
build/KCBase.olean: build/KCBase.lean
	elan run $(LEAN_TOOLCHAIN) lean -o $@ $<

build/DeclTT.olean: meta/proofs/DeclTT.lean build/KCBase.olean
	$(LEAN_CMD) -o $@ $<

build/KCDefs.lean: scripts/meta-export-lean.lisp $(KC_SRCS) | build/KCBase.lean
	mkdir -p build
	$(SBCL) --script scripts/meta-export-lean.lisp --import-base --defs-only $@
build/KCDefs.olean: build/KCDefs.lean build/KCBase.olean
	$(LEAN_CMD) -o $@ $<

build/KCSlice.lean: scripts/meta-export-lean.lisp $(KC_SRCS) | build/KCBase.lean
	mkdir -p build
	$(SBCL) --script scripts/meta-export-lean.lisp --import-defs --namespace Lean4Lisp.Kernel.Slice $@ name.kc level.kc expr.kc subst.kc env.kc decl.kc quot.kc
build/KCSlice.olean: build/KCSlice.lean build/KCDefs.olean
	$(LEAN_CMD) -o $@ $<

build/KCReadSlice.lean: scripts/meta-export-lean.lisp $(KC_SRCS) | build/KCBase.lean
	mkdir -p build
	$(SBCL) --script scripts/meta-export-lean.lisp --import-defs --namespace Lean4Lisp.Kernel.ReadSlice $@ name.kc level.kc expr.kc context.kc env.kc export.kc
build/KCReadSlice.olean: build/KCReadSlice.lean build/KCDefs.olean
	$(LEAN_CMD) -o $@ $<

build/KCLitSlice.lean: scripts/meta-export-lean.lisp $(KC_SRCS) | build/KCBase.lean
	mkdir -p build
	$(SBCL) --script scripts/meta-export-lean.lisp --import-defs --namespace Lean4Lisp.Kernel.LitSlice $@ name.kc level.kc expr.kc subst.kc context.kc env.kc quot.kc literal.kc
build/KCLitSlice.olean: build/KCLitSlice.lean build/KCDefs.olean
	$(LEAN_CMD) -o $@ $<

build/KCCoreSlice.lean: scripts/meta-export-lean.lisp $(KC_SRCS) | build/KCBase.lean
	mkdir -p build
	$(SBCL) --script scripts/meta-export-lean.lisp --import-defs --namespace Lean4Lisp.Kernel.CoreSlice $@ name.kc level.kc expr.kc subst.kc context.kc env.kc reduce.kc defeq.kc infer.kc
build/KCCoreSlice.olean: build/KCCoreSlice.lean build/KCDefs.olean
	$(LEAN_CMD) -o $@ $<

build/KCIndSlice.lean: scripts/meta-export-lean.lisp $(KC_SRCS) | build/KCBase.lean
	mkdir -p build
	$(SBCL) --script scripts/meta-export-lean.lisp --import-defs --namespace Lean4Lisp.Kernel.IndSlice $@ name.kc level.kc expr.kc subst.kc context.kc env.kc inductive.kc
build/KCIndSlice.olean: build/KCIndSlice.lean build/KCDefs.olean
	$(LEAN_CMD) -o $@ $<

build/KCNestSlice.lean: scripts/meta-export-lean.lisp $(KC_SRCS) | build/KCBase.lean
	mkdir -p build
	$(SBCL) --script scripts/meta-export-lean.lisp --import-defs --namespace Lean4Lisp.Kernel.NestSlice $@ name.kc level.kc expr.kc subst.kc context.kc env.kc nested.kc
build/KCNestSlice.olean: build/KCNestSlice.lean build/KCDefs.olean
	$(LEAN_CMD) -o $@ $<

build/KCModel.lean: scripts/meta-export-lean.lisp $(KC_SRCS) | build/KCBase.lean
	mkdir -p build
	$(SBCL) --script scripts/meta-export-lean.lisp --import-defs $@
build/KCModel.olean: build/KCModel.lean build/KCDefs.olean
	$(LEAN_CMD) -o $@ $<

build/O_SUB_3.olean: meta/proofs/O_SUB_3.lean build/KCSlice.olean
	$(LEAN_CMD) -o $@ $<
build/O_LVL_2.olean: meta/proofs/O_LVL_2.lean build/KCSlice.olean
	$(LEAN_CMD) -o $@ $<
build/O_LVL_1.olean: meta/proofs/O_LVL_1.lean build/KCSlice.olean build/O_LVL_2.olean
	$(LEAN_CMD) -o $@ $<
build/O_SUB_1_2.olean: meta/proofs/O_SUB_1_2.lean build/KCSlice.olean build/O_SUB_3.olean
	$(LEAN_CMD) -o $@ $<
build/O_ENV_1.olean: meta/proofs/O_ENV_1.lean build/KCSlice.olean
	$(LEAN_CMD) -o $@ $<
build/O_QUOT_1.olean: meta/proofs/O_QUOT_1.lean build/KCSlice.olean build/O_LVL_1.olean build/O_ENV_1.olean
	$(LEAN_CMD) -o $@ $<
build/O_DECL_1.olean: meta/proofs/O_DECL_1.lean build/KCSlice.olean build/O_LVL_1.olean build/O_ENV_1.olean build/O_SUB_1_2.olean build/O_QUOT_1.olean
	$(LEAN_CMD) -o $@ $<
build/O_READ_1.olean: meta/proofs/O_READ_1.lean build/KCReadSlice.olean
	$(LEAN_CMD) -o $@ $<
build/O_LIT_1_2.olean: meta/proofs/O_LIT_1_2.lean build/KCLitSlice.olean
	$(LEAN_CMD) -o $@ $<
build/O_CORE.olean: meta/proofs/O_CORE.lean build/KCCoreSlice.olean build/DeclTT.olean
	$(LEAN_CMD) -o $@ $<
build/O_IND.olean: meta/proofs/O_IND.lean build/KCIndSlice.olean
	$(LEAN_CMD) -o $@ $<
build/O_NEST_1.olean: meta/proofs/O_NEST_1.lean build/KCNestSlice.olean
	$(LEAN_CMD) -o $@ $<
build/O_END_TO_END.olean: meta/proofs/O_END_TO_END.lean build/KCModel.olean build/O_DECL_1.olean build/O_READ_1.olean build/O_LIT_1_2.olean build/O_CORE.olean build/O_IND.olean build/O_NEST_1.olean
	$(LEAN_CMD) -o $@ $<
build/O_INT_1.olean: meta/proofs/O_INT_1.lean build/KCBase.olean
	$(LEAN_CMD) -o $@ $<
build/DeclTTBridge.olean: meta/proofs/DeclTTBridge.lean build/O_END_TO_END.olean
	$(LEAN_CMD) -o $@ $<
build/O_INT_1_Bridge.olean: meta/proofs/O_INT_1_Bridge.lean build/O_INT_1.olean build/DeclTTBridge.olean
	$(LEAN_CMD) -o $@ $<
build/O_INT_1_Rust.olean: meta/proofs/O_INT_1_Rust.lean build/O_INT_1.olean build/O_INT_1_Bridge.olean
	$(LEAN_CMD) -o $@ $<

meta-proofs-lean: build/DeclTTBridge.olean build/O_INT_1.olean build/O_INT_1_Bridge.olean build/O_INT_1_Rust.olean

meta-self-verify: meta-proofs-lean exe kc-c
	LEAN_PATH=build elan run $(LEAN_TOOLCHAIN) leanexport O_LVL_2 -- \
	  Lean4Lisp.Proofs.O_LVL_2.O_LVL_2_semantic_subst \
	  Lean4Lisp.Proofs.O_LVL_2.O_LVL_2_instantiate_levels_nil > build/O_LVL_2.ndjson
	LEAN_PATH=build elan run $(LEAN_TOOLCHAIN) leanexport O_LVL_1 -- \
	  Lean4Lisp.Proofs.O_LVL_1.O_LVL_1_level_leq_sound \
	  Lean4Lisp.Proofs.O_LVL_1.O_LVL_1_level_equiv_sound > build/O_LVL_1.ndjson
	LEAN_PATH=build elan run $(LEAN_TOOLCHAIN) leanexport O_SUB_1_2 -- \
	  Lean4Lisp.Proofs.O_SUB_3.O_SUB_3_node_identity \
	  Lean4Lisp.Proofs.O_SUB_1_2.O_SUB_1_instantiate \
	  Lean4Lisp.Proofs.O_SUB_1_2.O_SUB_2_open_abstract > build/O_SUB_1_2.ndjson
	LEAN_PATH=build elan run $(LEAN_TOOLCHAIN) leanexport O_ENV_1 -- \
	  Lean4Lisp.Proofs.O_ENV_1.O_ENV_1_name_compare_order \
	  Lean4Lisp.Proofs.O_ENV_1.O_ENV_1_empty_env_lookup \
	  Lean4Lisp.Proofs.O_ENV_1.O_ENV_1_env_insert_sound \
	  Lean4Lisp.Proofs.O_ENV_1.O_ENV_1_env_insert_lookup \
	  Lean4Lisp.Proofs.O_ENV_1.O_ENV_1_env_insert_dup_aborts > build/O_ENV_1.ndjson
	LEAN_PATH=build elan run $(LEAN_TOOLCHAIN) leanexport O_QUOT_1 -- \
	  Lean4Lisp.Proofs.O_QUOT_1.O_QUOT_1_quot_uparams_ok_iff \
	  Lean4Lisp.Proofs.O_QUOT_1.O_QUOT_1_eq_shape_ok_sound \
	  Lean4Lisp.Proofs.O_QUOT_1.O_QUOT_1_quot_prereqs_ok_sound \
	  Lean4Lisp.Proofs.O_QUOT_1.O_QUOT_1_quot_type_exact \
	  Lean4Lisp.Proofs.O_QUOT_1.O_QUOT_1_check_quot_sound > build/O_QUOT_1.ndjson
	LEAN_PATH=build elan run $(LEAN_TOOLCHAIN) leanexport O_DECL_1 -- \
	  Lean4Lisp.Proofs.O_DECL_1.declProg_KCSlice \
	  Lean4Lisp.Proofs.O_DECL_1.O_DECL_1_check_fresh_sound \
	  Lean4Lisp.Proofs.O_DECL_1.O_DECL_1_check_uparams_sound \
	  Lean4Lisp.Proofs.O_DECL_1.O_DECL_1_check_closed_sound \
	  Lean4Lisp.Proofs.O_DECL_1.O_DECL_1_check_hint_sound \
	  Lean4Lisp.Proofs.O_DECL_1.O_DECL_1_name_insert_union_sound \
	  Lean4Lisp.Proofs.O_DECL_1.O_DECL_1_axioms_of_names_sound \
	  Lean4Lisp.Proofs.O_DECL_1.O_DECL_1_decl_height_sound \
	  Lean4Lisp.Proofs.O_DECL_1.O_DECL_1_check_kind_sound \
	  Lean4Lisp.Proofs.O_DECL_1.O_DECL_1_make_constant_sound \
	  Lean4Lisp.Proofs.O_DECL_1.O_DECL_1_check_declaration_sound > build/O_DECL_1.ndjson
	LEAN_PATH=build elan run $(LEAN_TOOLCHAIN) leanexport O_READ_1 -- \
	  Lean4Lisp.Proofs.O_READ_1.O_READ_1_rd_json_sound \
	  Lean4Lisp.Proofs.O_READ_1.O_READ_1_rd_header_sound \
	  Lean4Lisp.Proofs.O_READ_1.O_READ_1_rd_object_sound \
	  Lean4Lisp.Proofs.O_READ_1.O_READ_1_index_tables_sound \
	  Lean4Lisp.Proofs.O_READ_1.O_READ_1_read_lines_fold \
	  Lean4Lisp.Proofs.O_READ_1.DenotesExport_preserves_decl_count \
	  Lean4Lisp.Proofs.O_READ_1.DenotesExport_decl_nonempty \
	  Lean4Lisp.Proofs.O_READ_1.O_READ_1_read_export_sound > build/O_READ_1.ndjson
	LEAN_PATH=build elan run $(LEAN_TOOLCHAIN) leanexport O_LIT_1_2 -- \
	  Lean4Lisp.Proofs.O_LIT_1_2.litProg_KCLitSlice \
	  Lean4Lisp.Proofs.O_LIT_1_2.O_LIT_1_nat_shape_sound \
	  Lean4Lisp.Proofs.O_LIT_1_2.O_LIT_1_bool_shape_sound \
	  Lean4Lisp.Proofs.O_LIT_1_2.O_LIT_1_str_shape_sound \
	  Lean4Lisp.Proofs.O_LIT_1_2.O_LIT_1_nat_lit_expand_sound \
	  Lean4Lisp.Proofs.O_LIT_1_2.O_LIT_1_str_lit_expand_sound \
	  Lean4Lisp.Proofs.O_LIT_1_2.O_LIT_1_expr_dependencies_sound \
	  Lean4Lisp.Proofs.O_LIT_1_2.O_LIT_2_natop_compute_sound \
	  Lean4Lisp.Proofs.O_LIT_1_2.O_LIT_2_natop_valid_sound \
	  Lean4Lisp.Proofs.O_LIT_1_2.O_LIT_2_natop_step_sound > build/O_LIT_1_2.ndjson
	LEAN_PATH=build elan run $(LEAN_TOOLCHAIN) leanexport O_CORE -- \
	  Lean4Lisp.Proofs.O_CORE.coreProg_KCCoreSlice \
	  Lean4Lisp.Proofs.O_CORE.O_STR_1_fvar_bound \
	  Lean4Lisp.Proofs.O_CORE.O_STR_1_scope_local \
	  Lean4Lisp.Proofs.O_CORE.O_STR_1_scope_push \
	  Lean4Lisp.Proofs.O_CORE.O_STR_1_scope_truncate \
	  Lean4Lisp.Proofs.O_CORE.O_RED_1_head_step_sound \
	  Lean4Lisp.Proofs.O_CORE.O_RED_1_whnf_core_sound \
	  Lean4Lisp.Proofs.O_CORE.O_RED_1_reduce_core_sound \
	  Lean4Lisp.Proofs.O_CORE.O_RED_1_whnf_sound \
	  Lean4Lisp.Proofs.O_CORE.O_CONV_1_defeq_sound \
	  Lean4Lisp.Proofs.O_CORE.O_CONV_1_ensure_sort_sound \
	  Lean4Lisp.Proofs.O_CORE.O_CONV_1_ensure_pi_sound \
	  Lean4Lisp.Proofs.O_CORE.O_CONV_1_ensure_defeq_sound \
	  Lean4Lisp.Proofs.O_CORE.O_INF_1_infer_sound \
	  Lean4Lisp.Proofs.O_CORE.O_INF_1_check_expr_sound > build/O_CORE.ndjson
	LEAN_PATH=build elan run $(LEAN_TOOLCHAIN) leanexport O_IND -- \
	  Lean4Lisp.Proofs.O_IND.indProg_KCIndSlice \
	  Lean4Lisp.Proofs.O_IND.O_IND_1_open_close_sound \
	  Lean4Lisp.Proofs.O_IND.O_IND_1_check_types_sound \
	  Lean4Lisp.Proofs.O_IND.O_IND_1_positivity_sound \
	  Lean4Lisp.Proofs.O_IND.O_IND_2_ctor_fields_sound \
	  Lean4Lisp.Proofs.O_IND.O_IND_2_check_ctors_sound \
	  Lean4Lisp.Proofs.O_IND.O_IND_3_large_elim_sound \
	  Lean4Lisp.Proofs.O_IND.O_IND_3_k_like_sound \
	  Lean4Lisp.Proofs.O_IND.O_IND_3_block_flags_sound \
	  Lean4Lisp.Proofs.O_IND.O_IND_4_elim_name_sound \
	  Lean4Lisp.Proofs.O_IND.O_IND_4_generate_recursors_sound \
	  Lean4Lisp.Proofs.O_IND.O_IND_6_projectable_sound \
	  Lean4Lisp.Proofs.O_IND.O_IND_6_structure_like_sound \
	  Lean4Lisp.Proofs.O_IND.O_IND_6_inductive_prop_sound \
	  Lean4Lisp.Proofs.O_IND.O_IND_6_ctor_num_fields_sound \
	  Lean4Lisp.Proofs.O_IND.O_IND_5_stage_sound \
	  Lean4Lisp.Proofs.O_IND.O_IND_5_compare_claims_sound \
	  Lean4Lisp.Proofs.O_IND.O_IND_5_check_inductive_sound > build/O_IND.ndjson
	LEAN_PATH=build elan run $(LEAN_TOOLCHAIN) leanexport O_NEST_1 -- \
	  Lean4Lisp.Proofs.O_NEST_1.nestProg_KCNestSlice \
	  Lean4Lisp.Proofs.O_NEST_1.O_NEST_1_param_opening_sound \
	  Lean4Lisp.Proofs.O_NEST_1.O_NEST_1_fresh_aux_name_sound \
	  Lean4Lisp.Proofs.O_NEST_1.O_NEST_1_make_auxes_sound \
	  Lean4Lisp.Proofs.O_NEST_1.O_NEST_1_translate_sound \
	  Lean4Lisp.Proofs.O_NEST_1.O_NEST_1_check_nested_fresh_sound \
	  Lean4Lisp.Proofs.O_NEST_1.O_NEST_1_restore_sound \
	  Lean4Lisp.Proofs.O_NEST_1.O_NEST_1_check_original_ctors_sound \
	  Lean4Lisp.Proofs.O_NEST_1.O_NEST_1_check_bodies_sound \
	  Lean4Lisp.Proofs.O_NEST_1.O_NEST_1_original_view_sound \
	  Lean4Lisp.Proofs.O_NEST_1.O_NEST_1_finish_nested_sound \
	  Lean4Lisp.Proofs.O_NEST_1.O_NEST_1_check_nested_sound > build/O_NEST_1.ndjson
	LEAN_PATH=build elan run $(LEAN_TOOLCHAIN) leanexport O_END_TO_END -- \
	  Lean4Lisp.Proofs.O_END_TO_END.quotProg_KCModel \
	  Lean4Lisp.Proofs.O_END_TO_END.litProg_KCModel \
	  Lean4Lisp.Proofs.O_END_TO_END.declProg_KCModel \
	  Lean4Lisp.Proofs.O_END_TO_END.coreProg_KCModel \
	  Lean4Lisp.Proofs.O_END_TO_END.nestProg_KCModel_wf \
	  Lean4Lisp.Proofs.O_END_TO_END.indProg_KCModel \
	  Lean4Lisp.Proofs.O_END_TO_END.O_END_TO_END_kernel_sound > build/O_END_TO_END.ndjson
	LEAN_PATH=build elan run $(LEAN_TOOLCHAIN) leanexport DeclTTBridge -- \
	  Lean4Lisp.Proofs.DeclTTBridge.declTypeTheory \
	  Lean4Lisp.Proofs.DeclTTBridge.coreProg_concrete \
	  Lean4Lisp.Proofs.DeclTTBridge.O_END_TO_END_concrete_kernel_sound > build/DeclTTBridge.ndjson
	LEAN_PATH=build elan run $(LEAN_TOOLCHAIN) leanexport O_INT_1_Rust -- \
	  Lean4Lisp.Proofs.O_INT_1_Rust.mkCon_sound \
	  Lean4Lisp.Proofs.O_INT_1_Rust.runArenaCEK_refines_cek \
	  Lean4Lisp.Proofs.O_INT_1_Rust.O_INT_1_rust_arena_defeq_sound \
	  Lean4Lisp.Proofs.O_INT_1_Rust.O_INT_1_rust_arena_infer_sound > build/O_INT_1_Rust.ndjson
	./build/lean4lisp check --engine kc --certify-c --no-extensions --quiet build/O_LVL_2.ndjson
	./build/lean4lisp check --engine cl --allow-standard-axioms --no-extensions --quiet build/O_LVL_2.ndjson
	./build/lean4lisp check --engine kc --certify-c --no-extensions --quiet build/O_LVL_1.ndjson
	./build/lean4lisp check --engine cl --allow-standard-axioms --no-extensions --quiet build/O_LVL_1.ndjson
	./build/lean4lisp check --engine kc --certify-c --no-extensions --quiet build/O_SUB_1_2.ndjson
	./build/lean4lisp check --engine cl --allow-standard-axioms --no-extensions --quiet build/O_SUB_1_2.ndjson
	./build/lean4lisp check --engine kc --certify-c --no-extensions --quiet build/O_ENV_1.ndjson
	./build/lean4lisp check --engine cl --allow-standard-axioms --no-extensions --quiet build/O_ENV_1.ndjson
	./build/lean4lisp check --engine kc --certify-c --no-extensions --quiet build/O_QUOT_1.ndjson
	./build/lean4lisp check --engine cl --allow-standard-axioms --no-extensions --quiet build/O_QUOT_1.ndjson
	./build/lean4lisp check --engine kc --certify-c --no-extensions --quiet build/O_DECL_1.ndjson
	./build/lean4lisp check --engine cl --allow-standard-axioms --no-extensions --quiet build/O_DECL_1.ndjson
	./build/lean4lisp check --engine kc --certify-c --no-extensions --quiet build/O_READ_1.ndjson
	./build/lean4lisp check --engine cl --allow-standard-axioms --no-extensions --quiet build/O_READ_1.ndjson
	./build/lean4lisp check --engine kc --certify-c --no-extensions --quiet build/O_LIT_1_2.ndjson
	./build/lean4lisp check --engine cl --allow-standard-axioms --no-extensions --quiet build/O_LIT_1_2.ndjson
	./build/lean4lisp check --engine kc --certify-c --no-extensions --quiet build/O_CORE.ndjson
	./build/lean4lisp check --engine cl --allow-standard-axioms --no-extensions --quiet build/O_CORE.ndjson
	./build/lean4lisp check --engine kc --certify-c --no-extensions --quiet build/O_IND.ndjson
	./build/lean4lisp check --engine cl --allow-standard-axioms --no-extensions --quiet build/O_IND.ndjson
	./build/lean4lisp check --engine kc --certify-c --no-extensions --quiet build/O_NEST_1.ndjson
	./build/lean4lisp check --engine cl --allow-standard-axioms --no-extensions --quiet build/O_NEST_1.ndjson
	./build/lean4lisp check --engine kc --certify-c --no-extensions --quiet build/O_END_TO_END.ndjson
	./build/lean4lisp check --engine cl --allow-standard-axioms --no-extensions --quiet build/O_END_TO_END.ndjson
	./build/lean4lisp check --engine kc --certify-c --no-extensions --quiet build/DeclTTBridge.ndjson
	./build/lean4lisp check --engine cl --allow-standard-axioms --no-extensions --quiet build/DeclTTBridge.ndjson
	./build/lean4lisp check --engine kc --certify-c --no-extensions --quiet build/O_INT_1_Rust.ndjson
	./build/lean4lisp check --engine cl --allow-standard-axioms --no-extensions --quiet build/O_INT_1_Rust.ndjson

meta-trace:
	$(SBCL) --script scripts/meta-trace.lisp

meta-mutate:
	$(SBCL) --script scripts/meta-mutate.lisp

meta-opt-bench:
	$(SBCL) --script scripts/meta-opt-bench.lisp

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

# Standalone C11 reference interpreter for KC (zero external dependencies).
kc-c:
	mkdir -p build
	$(CC) -std=c11 -O3 -pthread -Wall -Wextra -D_POSIX_C_SOURCE=200809L kc/ref/interp.c -o build/kc-interp

# Zero-unsafe, zero-dependency, Aeneas-friendly Rust KC reference interpreter (IP-8 Stage 1).
kc-rs:
	mkdir -p build
	cargo build --release --manifest-path kc/ref-rs/Cargo.toml
	cp kc/ref-rs/target/release/kc-interp-rs build/kc-interp-rs

kc-diff-rs: kc-rs
	KC_C_INTERP=$(CURDIR)/build/kc-interp-rs python3 kc/test/diff.py --c-vs-py --fail-fast

# Rattle KC reference certifier (kc/ref-rt): fast rustc preflight + verified Rattle x86-64 O3 build.
kc-rt-rustc:
	mkdir -p build
	rustc -C opt-level=3 --edition 2024 kc/ref-rt/src/main.rs -o build/kc-interp-rt

kc-rt:
	mkdir -p build
	cd kc/ref-rt && bazel build //:kc_interp_rt
	install -m 755 kc/ref-rt/bazel-bin/kc_interp_rt build/kc-interp-rt

kc-diff-rt:
	@if [ -x corpus/rattle/rattle/build/rattle ] && command -v bazel >/dev/null 2>&1; then \
	  $(MAKE) kc-rt; \
	else \
	  $(MAKE) kc-rt-rustc; \
	fi
	KC_C_INTERP=$(CURDIR)/build/kc-interp-rt python3 -I kc/test/diff.py --c-vs-py --fail-fast

# Flat 18-opcode KC-Bytecode compiler & stack VM spike (OP-5, A-HOST minimization).
kc-vm:
	mkdir -p build
	$(CC) -std=c11 -O3 -Wall -Wextra -Werror -D_POSIX_C_SOURCE=200809L kc/vm/kc_vm.c -o build/kc-vm

kc-diff-vm: kc-vm
	KC_C_INTERP=$(CURDIR)/build/kc-vm python3 -I kc/test/diff.py --c-vs-py --fail-fast

# Standing ASan+UBSan + 64 KiB GC + narrowed-counter + C TCB audit gate (IP-3, R-KC-10).
kc-c-san:
	mkdir -p build
	python3 scripts/check-c-tcb.py
	$(CC) -std=c11 -O1 -g -pthread -Wall -Wextra -Werror -fsanitize=address,undefined -fno-sanitize-recover=all -D_POSIX_C_SOURCE=200809L -DGC_THRESHOLD=65536 -DKC_SAN_CHECKS kc/ref/interp.c -o build/kc-interp-san
	ASAN_OPTIONS=detect_leaks=0 KC_C_INTERP=$(CURDIR)/build/kc-interp-san python3 kc/test/diff.py --c-vs-py --random 0 --fail-fast
	ASAN_OPTIONS=detect_leaks=0 ./build/kc-interp-san --check-export test/data/export/poly-id.ndjson kernel/*.kc
	ASAN_OPTIONS=detect_leaks=0 ./build/kc-interp-san --check-export test/data/export/poly-id.ndjson --verify-shelf kernel/*.kc
	ASAN_OPTIONS=detect_leaks=0 ./build/kc-interp-san --check-export test/data/export/poly-id.ndjson --jobs 2 --shelve-theorems --verify-shelf kernel/*.kc
	python3 scripts/test-kc-c-small-limits.py

# Native KC-to-C compiled kernel (compiled from kernel/*.kc via scripts/kc-compile-c.lisp).
kc-native:
	mkdir -p build
	$(SBCL) --script scripts/kc-compile-c.lisp build/kc-kernel-gen.c kernel/*.kc
	$(CC) -std=c11 -O3 -pthread -Wall -Wextra -I. -D_POSIX_C_SOURCE=200809L -DKC_NATIVE_GENERATED=\"build/kc-kernel-gen.c\" kc/ref/interp.c -o build/kc-native

# Differential test: CL reference, Python reference, C reference, compiled path.
kc-diff: kc-c
	scripts/kc-diff.sh

# Limit-ladder monotonicity harness (IP-2, SPEC §9, R-T-1, R-RES-1..2).
limit-ladder: exe
	python3 scripts/limit-ladder.py --self-test
	python3 scripts/limit-ladder.py

# Static C recursion audit & nesting-depth floor (IP-5).
recursion-audit:
	python3 scripts/recursion-audit-c.py

nesting-floor: exe
	python3 scripts/nesting-floor.py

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

# Untrusted C11 & GPU (PTX over libcuda.so.1) fast comprehension proposers (OP-6).
ndjson-fast:
	mkdir -p build
	$(CC) -std=c11 -O3 -Wall -Wextra -Werror -D_POSIX_C_SOURCE=200809L scripts/ndjson-fast.c -o build/ndjson-fast

gpu:
	mkdir -p build
	$(CC) -std=c11 -O3 -pthread -Wall -Wextra -Werror -D_POSIX_C_SOURCE=200809L gpu/l4l_gpu.c -ldl -o build/l4l-gpu

# Certified foundational census across compiled meta/variant.lisp overlays (OP-7).
census: kc-c
	$(SBCL) --script scripts/build-variants.lisp
	python3 -I scripts/census.py

# Pure C11 Foundational Portability, Phase 3 Variants & Phase 4 Badge regression suite.
port-plan-test: kc-c ndjson-fast
	$(SBCL) --script scripts/build-variants.lisp
	python3 -I scripts/test-port-plan.py

# Standalone no-trusted-prelude adversarial corpus check (OP-9).
no-trusted-prelude-test: exe kc-c
	python3 -I scripts/test-no-trusted-prelude.py

# Zero-SBCL / zero-Lean portable certifier, grader & referee tarball (< 5 MiB, M3).
dist-certifier: kc-c kc-native ndjson-fast
	$(SBCL) --script scripts/build-variants.lisp
	python3 -I scripts/package-certifier.py --self-test

# Pure-KC -> native x86-64 static ELF64 self-bootstrapped compiler M1 & M2 targets.
kc-self-test:
	$(SBCL) --script scripts/kc-self-test.lisp

kc-bootstrap:
	$(SBCL) --script scripts/kc-bootstrap-fixedpoint.lisp build/kc-cc-1
	(for f in compiler/bytes.kc compiler/elf.kc compiler/x86.kc compiler/parse.kc compiler/runtime.kc compiler/codegen.kc compiler/driver.kc; do cat "$$f"; printf '\n'; done) | ./build/kc-cc-1 > build/kc-cc-2
	chmod +x build/kc-cc-2
	cmp build/kc-cc-1 build/kc-cc-2
	sha256sum build/kc-cc-1 build/kc-cc-2

# Standalone 100% pure-Lisp self-compiled native x86-64 Lean 4 proof kernel (zero C, zero libc, zero SBCL).
kc-self-kernel: kc-bootstrap
	(for f in kernel/*.kc compiler/kernel-cli.kc; do cat "$$f"; printf '\n'; done) | ./build/kc-cc-2 > build/lean4lisp-native-kernel
	chmod +x build/lean4lisp-native-kernel

