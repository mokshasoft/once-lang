# Makefile for Once formal verification (Agda proofs)
#
# PREREQUISITE: Run from within 'nix develop' shell (from repo root).
#
# Full compiler:
#   make              - Build all targets (same as 'make compiler')
#   make compiler     - Build all targets
#
# Pipeline steps (target-independent):
#   make frontend     - Parse → TypeCheck → Optimize → Fusion
#   make parser       - Parser
#   make typecheck    - Verified type checker
#   make optimize     - Optimizer: trace preservation + one example per rule
#   make fusion       - Fusion/deforestation
#
# Standalone proofs (not part of compilation pipeline):
#   make postulates   - Core postulates (pulled in automatically)
#
# Target-specific steps (step-target):
#   make ccc-x86-64    - CCC code gen for X86-64
#   make compiler      - Verify the whole compiler (= certified; apex + bundle)
#   make certified     - Correctness (CorrectCompiler) AND VerifiedTypeChecker
#   make check-all     - Type-check EVERY module (island-rot backstop)
#
# Dead code analysis (requires patched Agda):
#   make dead-code-ccc-x86-64 - Dead code analysis for X86-64 CCC
#
# Utilities:
#   make agda MODULE=path  - Type-check single module
#   make malonzo           - Extract compiler to Haskell
#   make clean             - Remove build artifacts

#-----------------------------------------------------------------------------
# Agda command setup
#-----------------------------------------------------------------------------

define AGDA_CMD
STD_LIB=$$(find /nix/store -maxdepth 2 -name "standard-library.agda-lib" 2>/dev/null | head -1); \
if [ -z "$$STD_LIB" ]; then echo "Error: standard-library not found in Nix store"; exit 1; fi; \
AGDA_RUN=; \
if [ -z "$$AGDA_SAFE_ACTIVE" ] && [ -z "$$AGDA_SAFE_DISABLE" ]; then AGDA_RUN="$(CURDIR)/scripts/agda-safe.sh --exec"; fi; \
unset AGDA_DIR; $(CURDIR)/scripts/watchdog.sh $${AGDA_UNIT_SECS:-60} $$AGDA_RUN agda --library-file=<(echo "$$STD_LIB"; echo "Once.agda-lib")
endef
# Every agda run goes through scripts/watchdog.sh, the module time cap: a module that
# checks for more than AGDA_UNIT_SECS (default 60) seconds without a new "Checking" line
# kills the run and is named; the run's slowest module is reported at the end.
# And through scripts/agda-safe.sh (a cgroup memory cap), so a
# runaway type-check from ANY target can only kill agda — never the session
# that launched it. Set AGDA_SAFE_DISABLE=1 to opt out (e.g. CI with its own
# memory controls). AGDA_SAFE_ACTIVE=1 means "already inside a scope".

#-----------------------------------------------------------------------------
# Default target
#-----------------------------------------------------------------------------

.PHONY: all
all: certified

#-----------------------------------------------------------------------------
# Pipeline: Frontend (target-independent)
#-----------------------------------------------------------------------------

.PHONY: parser
parser:
	@echo "Type-checking parser..."
	@sh -c '$(AGDA_CMD) Once/Parser.agda'

.PHONY: typecheck
typecheck:
	@echo "Type-checking verified type checker..."
	@sh -c '$(AGDA_CMD) Once/TypeCheck.agda'

# The SHIPPED artefact: correctness (Once.Adequacy.CorrectCompiler) CONJOINED
# with the well-behavedness bundle (Once.TypeCheck.Verified — determinism,
# totality, error-preservation, frontend identities). A single entry that gates
# BOTH; a regression in either fails this target. See Once/Certified.agda.
# The room the apex needs: loading its interfaces alone (778 MB) holds 5.9 GB live
# (D928), so the heap may reach 7000M, 5600M of it in RAM and the rest in swap.
# The load prints nothing for 160 s, so the silence watchdog gets 600. A caller's own
# setting wins.
CERT_ENV = AGDA_UNIT_SECS=$${AGDA_UNIT_SECS:-600} AGDA_SAFE_MEM_MAX=$${AGDA_SAFE_MEM_MAX:-5600M} \
  AGDA_SAFE_SWAP_MAX=$${AGDA_SAFE_SWAP_MAX:-3G} \
  GHCRTS="$${GHCRTS:--M7000m -c -A32m}"

.PHONY: certified
certified:
	@echo "Type-checking the certified artefact (correctness AND well-behavedness)..."
	@# One process over the whole cone. From a cold _build use `certified-per-module`.
	@$(CERT_ENV) sh -c '$(AGDA_CMD) Once/Certified.agda'

# The same artefact, its cone in agda-safe's default cap (3300M: two sessions fit),
# one module per process, leaves first, then the apex, which only loads fresh
# interfaces (in the room above). A module whose interface is fresh is skipped, so a
# warm run is quick; a cold one takes about 2.5 h (plan 0.152 E).
.PHONY: certified-per-module
certified-per-module:
	@echo "Type-checking the certified artefact, one module per process..."
	@python3 scripts/check-cone.py Once/Certified.agda -- sh -c '$(AGDA_CMD) "$$1"' _
	@$(CERT_ENV) sh -c '$(AGDA_CMD) Once/Certified.agda'

.PHONY: lint-imports
lint-imports:
	@./scripts/lint-imports.sh

# The back end does not depend on the front end (plan 0.152 B): a ratchet over
# the back-end modules whose import closure reaches a surface module.
.PHONY: layer-gate
layer-gate:
	@./scripts/layer-gate.py

.PHONY: backstop
# The island backstop: every module except scripts/backstop.islands (MERGE.md §5),
# reachable from the apex or not, so an off-apex proof cannot rot silently (as
# ErrorProofs did). One module per Agda process, leaves first, via agda-profile.py;
# modules that already passed with the same content are skipped.
backstop:
	@scripts/backstop.sh

# Every mechanical merge gate in one go (MERGE.md §5): the ratchets and the
# metatheory boundary first (seconds),
# then the backstop and the certified apex, then the codegen freeze (the emitted code,
# about 15 min). (lint-imports is not part of it:
# under -W error, the backstop and the apex already fail on a stale import.)
.PHONY: merge-gate
merge-gate: public-gate layer-gate pragma-gate with-gate metatheory-gate spec-gate implementation-gate backstop certified codegen-gate
	@echo "merge-gate: OK"

# Per-module cost: wall time and peak memory, one Agda process per module,
# leaves first, on a staged copy of HEAD (your _build is untouched). Resumes;
# `make profile-report` prints the worst offenders. Hours for the whole tree.
.PHONY: profile profile-report
profile:
	@scripts/agda-profile.py --work $(HOME)/.cache/once-profile/master
profile-report:
	@scripts/agda-profile.py --report --work $(HOME)/.cache/once-profile/master

.PHONY: check-all
check-all:
	@echo "module Everything where" > Everything.agda
	@find Once -name '*.agda' | LC_ALL=C sort | sed 's|/|.|g; s|\.agda$$||; s|^|import |' >> Everything.agda
	@sh -c '$(AGDA_CMD) Everything.agda'; status=$$?; rm -f Everything.agda Everything.agdai; exit $$status



.PHONY: optimize
optimize:
	@echo "Type-checking the optimizer's proof and rule examples..."
	@sh -c '$(AGDA_CMD) Once/Adequacy/OptimizePreserves.agda' && sh -c '$(AGDA_CMD) Once/Optimize/Examples.agda'

.PHONY: fusion
fusion:
	@echo "Type-checking fusion/deforestation..."
	@sh -c '$(AGDA_CMD) Once/Fusion/Correct.agda'

.PHONY: frontend
frontend: parser typecheck optimize fusion
	@echo "Frontend proofs type-check successfully!"

#-----------------------------------------------------------------------------
# Standalone proofs (not part of compilation pipeline)
#-----------------------------------------------------------------------------

.PHONY: postulates
postulates:
	@echo "Type-checking postulates..."
	@sh -c '$(AGDA_CMD) Once/Postulates.agda'


#-----------------------------------------------------------------------------
# Pipeline: CCC Backend (target-specific)
#-----------------------------------------------------------------------------

.PHONY: ccc-x86-64
ccc-x86-64:
	@echo "Type-checking X86-64 CCC backend (Target instance)..."
	@sh -c '$(AGDA_CMD) Once/CCC/Target/X86-64/File.agda'

.PHONY: ccc-x86-32
ccc-x86-32:
	@echo "Type-checking X86-32 CCC backend (Target instance)..."
	@sh -c '$(AGDA_CMD) Once/CCC/Target/X86-32/File.agda'

.PHONY: ccc-riscv64
ccc-riscv64:
	@echo "Type-checking RISC-V 64 CCC backend (Target instance)..."
	@sh -c '$(AGDA_CMD) Once/CCC/Target/RiscV64/File.agda'
# Plan 0.65: `RegRoles`, `FlatComposition`, `FlatCorrespondence`,
# `FlatSimulation` and `ResourceBounds` USED to be named here because nothing
# imported them. They are now reachable from the apex —
# `ArchCorrectness.RiscV64 → ResourceBounds → FlatSimulation →
# {FlatComposition, FlatCorrespondence} → RegRoles` — so the `certified`
# cluster covers them and naming them here would be a crutch pretending to be
# a gate. `StepLemmas` is the one that is still an island: its consumers are
# G2's block-steps, which do not exist yet.
	@sh -c '$(AGDA_CMD) Once/Adequacy/ArchCorrectness/RiscV64/StepLemmas.agda'

#-----------------------------------------------------------------------------
# Pipeline: Arithmetic Primitives (target-specific)
#-----------------------------------------------------------------------------


#-----------------------------------------------------------------------------
# Full Compiler (frontend + target)
#-----------------------------------------------------------------------------

.PHONY: compiler-x86-32
compiler-x86-32: frontend ccc-x86-32
	@echo "X86-32 compiler proofs type-check successfully!"

.PHONY: compiler-riscv64
compiler-riscv64: frontend ccc-riscv64
	@echo "RISC-V 64 compiler proofs type-check successfully!"

# The apex verification is `certified` (Once.Certified — the arch-generic
# `CorrectCompiler` proof for every target via `arch-correctness`, conjoined
# with the `VerifiedTypeChecker` bundle). The former `Once/Compile/EndToEnd.agda`
# single-entry target was removed: that module no longer exists.
.PHONY: compiler
compiler: certified
	@echo "Compiler verified (correctness + well-behavedness)!"

.PHONY: compiler-all
compiler-all: certified compiler-x86-32 compiler-riscv64
	@echo "All-arch compiler proofs type-check successfully!"

#-----------------------------------------------------------------------------
# MAlonzo Extraction
#-----------------------------------------------------------------------------

.PHONY: check-extraction-sync
check-extraction-sync:
	@$(CURDIR)/scripts/check-extraction-sync.sh

.PHONY: pragma-gate
# D242: no check-disabling pragma in the certified/compiler closure (zero tolerance, plan 0.153).
pragma-gate:
	@scripts/pragma-gate.sh

.PHONY: public-gate
# Plan 0.92 S0: no new `public` re-export; the baseline only shrinks.
public-gate:
	@scripts/public-gate.sh

.PHONY: with-gate
# No new with/rewrite (plan 0.156): a per-module ratchet on scripts/with-gate.baseline.
with-gate:
	@scripts/with-gate.sh

.PHONY: spec-gate
# The Spec imports only the Spec (plan 0.114): a ratchet on its full import closure;
# and the Spec is frozen at its approved hashes (scripts/spec.sha256).
spec-gate:
	@python3 scripts/spec-import-closure.py --gate
	@scripts/spec-freeze.sh --gate

.PHONY: spec-approve
# The Spec freeze: record the current Spec as approved. Only after the user
# approved the change (scripts/spec-freeze.sh).
spec-approve:
	@scripts/spec-freeze.sh --approve

.PHONY: codegen-gate
# The emitted code is frozen (plan 0.164): every corpus program x target x codegen
# setting (24 per target) built with --save-temps, each .s hashed and compared with
# scripts/codegen.sha256; on a difference it prints the changed builds and their
# measurement, and fails. Needs the cabal-built compiler and the riscv64 cross binutils.
codegen-gate:
	@scripts/codegen-freeze.sh --gate

.PHONY: codegen-approve
# The codegen freeze: record the current emitted code and its corpus totals
# (scripts/codegen-totals.txt). Only after the user approved the change.
codegen-approve:
	@scripts/codegen-freeze.sh --approve

.PHONY: implementation-gate
# Plan 0.138 §5: the implementation Spec (Once.Implementation) is statements only,
# and only Once.Certified imports it.
implementation-gate:
	@scripts/implementation-gate.sh

.PHONY: metatheory-gate
# D304: the language's metatheory (Once/Metatheory) imports only the Spec side.
metatheory-gate:
	@scripts/metatheory-gate.sh

.PHONY: malonzo
malonzo:
	@echo "Extracting compiler via MAlonzo..."
	@mkdir -p _build/malonzo
	@# Extract from Once/Extract/Root.agda: what the CLI runs, and nothing else
	@# (the correctness theorem, Once/Certified.agda, is proved, not run).
	@sh -c '$(AGDA_CMD) -c --no-main --ghc-dont-call-ghc --compile-dir=_build/malonzo Once/Extract/Root.agda'
	@echo "Copying extracted modules to compiler..."
	@rm -rf ../compiler/src/MAlonzo/Code/Once
	@mkdir -p ../compiler/src/MAlonzo/Code/Once
	@cp -r _build/malonzo/MAlonzo/Code/Once/* ../compiler/src/MAlonzo/Code/Once/
	@echo "Done! MAlonzo modules extracted to compiler/src/MAlonzo/Code/Once/"

#-----------------------------------------------------------------------------
# Dead Code Analysis (requires patched Agda with --dead-code)
#-----------------------------------------------------------------------------

.PHONY: dead-code-ccc-x86-64
dead-code-ccc-x86-64:
	@echo "Running dead code analysis on X86-64 (Adequacy apex)..."
	@./run-dead-code.sh Once.Adequacy.ArchCorrectness.X86-64.Sim.x86-64-sim Once/Adequacy/ArchCorrectness/X86-64/Sim.agda

#-----------------------------------------------------------------------------
# Postulate Detection
#-----------------------------------------------------------------------------

# Patched Agda command (for --warn-postulates)
# Uses local writable stdlib cache for interface files
PATCHED_AGDA := $(shell ls -t /home/whatever/Repo/OpenSource/agda/dist-newstyle/build/x86-64-linux/ghc-*/Agda-2.8.0/x/agda/build/agda/agda 2>/dev/null | head -1)
LOCAL_STD_LIB_DIR := $(HOME)/_stdlib-cache

define PATCHED_AGDA_CMD
if [ ! -f "$(LOCAL_STD_LIB_DIR)/standard-library.agda-lib" ]; then \
  NIX_STD_LIB_DIR=$$(dirname $$(find /nix/store -maxdepth 2 -name "standard-library.agda-lib" 2>/dev/null | head -1)); \
  echo "Creating local writable copy of stdlib..."; \
  mkdir -p "$(LOCAL_STD_LIB_DIR)"; \
  cp -r "$$NIX_STD_LIB_DIR"/* "$(LOCAL_STD_LIB_DIR)"/; \
  chmod -R u+w "$(LOCAL_STD_LIB_DIR)"; \
fi; \
unset AGDA_DIR; export LC_ALL=en_US.utf8; $(PATCHED_AGDA) --library-file=<(echo "$(LOCAL_STD_LIB_DIR)/standard-library.agda-lib"; echo "Once.agda-lib") --transliterate --warn-postulates
endef

# Fast grep scan for postulates
.PHONY: postulates-grep
postulates-grep:
	@echo "Scanning for postulates (grep)..."
	@grep -rn "^postulate$$\|^postulate $$" --include="*.agda" Once/ || echo "No postulates found."
	@grep -rn "^ *postulate$$\|^ *postulate " --include="*.agda" Once/ || true

# Audit surface for `{-# CATCHALL #-}` pragmas (plan 0.9).
# Each marker silences a CoverageNoExactSplit warning on a deliberate
# catch-all. Treat this list the way `make postulates-grep` is treated:
# small, finite, every entry justified.
.PHONY: catchalls
catchalls:
	@echo "Scanning for {-# CATCHALL #-} pragmas..."
	@grep -rn "{-# CATCHALL #-}" --include="*.agda" Once/ | sort || echo "No CATCHALL pragmas found."

# Census of remaining CoverageNoExactSplit warning sites (plan 0.9
# discipline backlog — not promoted to error yet). Each site is a
# catch-all that hasn't been refactored to exhaustive enumeration or
# explicitly marked CATCHALL. None are in the bug-hiding class
# (silent state-mutation absorption); those were closed in phases B
# and D. Run after a fresh build; reads from $(CENSUS_LOG).
CENSUS_LOG ?= /tmp/once-exact-split-census.log
.PHONY: exact-split-census
exact-split-census:
	@echo "Building with --exact-split warnings → $(CENSUS_LOG)..."
	@$(MAKE) compiler 2>&1 | tee $(CENSUS_LOG) > /dev/null || true
	@echo "Unique CoverageNoExactSplit sites:"
	@grep "warning: -W\[no\]CoverageNoExactSplit" $(CENSUS_LOG) | \
	  sed 's|.*formal/||; s|: warning.*||' | sort -u | tee /dev/stderr | wc -l

# Precise postulate detection using patched Agda (X86-64 CCC: Dispatcher + Refinement + CodeGen)
.PHONY: postulates-ccc-x86-64
postulates-ccc-x86-64:
	@echo "Checking postulates in X86-64 CCC (Target instance)..."
	@sh -c '$(PATCHED_AGDA_CMD) --warn-postulates Once/CCC/Target/X86-64/File.agda'

# Precise postulate detection using patched Agda (X86-64 Arith)

.PHONY: postulates-x86-64
postulates-x86-64: postulates-ccc-x86-64 postulates-arith-x86-64
	@echo "Postulate check complete for X86-64."

#-----------------------------------------------------------------------------
# Denotational-semantics TP-cleanliness gate (D062)
#-----------------------------------------------------------------------------

# Fast iteration tracker (grep only, no Agda run): scans the denotational
# meaning's transitive import closure for TERMINATING / trustMe / --sized-types
# / postulate. Pass roots as args; default = the semantic core (evalᴰ + ⟦_⟧ˢ).
# NOTE: this is import-closure, a CONSERVATIVE over-approximation of the
# use-chain — it also surfaces in-closure-but-unused pragmas (e.g. the abstract
# machine's exec-loop, pulled via CCC.IR). GREEN ⟹ definitely TP-clean.
.PHONY: denot-audit
denot-audit:
	@bash scripts/denot-audit.sh

# The denotational TP gate (D062). GREEN ⟹ the meaning's import closure is free
# of the escape hatches that would break totality/productivity: TERMINATING /
# NON_TERMINATING / primTrustMe / --sized-types. This is the right gate because
# the meaning legitimately RESTS ON two declared extensionality axioms — `funext`
# (function extensionality) and `bisimS-to-eq` (coalgebraic extensionality,
# bisimilar ⟹ equal) — which are valid (Cubical-provable) but which a raw `agda
# --safe` rejects outright (`--safe` forbids ALL postulates). So the gate is the
# escape-hatch audit, not `--safe`. (Postulate-level cleanliness — discharging
# the SigOp/arith value contracts and parameterising over the two axioms — is the
# stricter `denot-safe-strict` target below, intentionally axiom-blocked.)
.PHONY: denot-safe
denot-safe:
	@bash scripts/denot-audit.sh

# Stricter aspirational check: the REAL meaning module under `agda --safe`. This
# additionally rejects incomplete patterns / unsolved metas / any unsafe pragma —
# but is BLOCKED (by design, not by a gap) on the accepted axioms `funext` /
# `bisimS-to-eq` and the deferred SigOp/arith value contracts. Not expected green
# until those are parameterised away / discharged. Run to see the residual list.
.PHONY: denot-safe-strict
denot-safe-strict:
	@echo "Type-checking the denotational meaning (Once.Denotation.DenotTrace) under --safe..."
	@sh -c '$(AGDA_CMD) --safe Once.Denotation.DenotTrace.agda'

#-----------------------------------------------------------------------------
# Utilities
#-----------------------------------------------------------------------------

# Memory safety for this (and every agda target) lives in AGDA_CMD above.
.PHONY: agda
# Apex roots get the apex cap, as Certified does (the user, 2026-12-09). The
# per-arch --vcode roots peak at about 3.1 GB of live heap: most of it is Agda
# 2.8 storing each imported module's scope in every interface (Agda is not
# patched for it, the user, 2026-12-09).
APEX_ROOTS := Once/Adequacy/VCodeCorrect/X86-64.agda Once/Adequacy/VCodeCorrect/X86-32.agda \
  Once/Adequacy/VCodeCorrect/RiscV64.agda

agda:
	@if [ -z "$(MODULE)" ]; then echo "Usage: make agda MODULE=Once/Path/To/File.agda"; exit 1; fi
	@echo "Type-checking $(MODULE)..."
	@$(if $(filter $(MODULE),$(APEX_ROOTS)),AGDA_SAFE_MEM_MAX=$${AGDA_SAFE_MEM_MAX:-4500M}) sh -c '$(AGDA_CMD) $(MODULE)'

.PHONY: clean
clean:
	rm -rf _build
	find . -name "*.agdai" -delete

#-----------------------------------------------------------------------------
# Legacy targets (other architectures - paths need updating)
#-----------------------------------------------------------------------------

# TODO: Add when needed:
#   ccc-x86, arith-x86, compiler-x86
#   ccc-riscv64, arith-riscv64, compiler-riscv64
