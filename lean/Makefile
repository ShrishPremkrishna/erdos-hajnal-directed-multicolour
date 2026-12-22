# Direct build against a prebuilt Mathlib, compiling only what changed.
#   make -j2 LEAN_PACKAGE_DIR=/path/to/.lake/packages
# Without a prebuilt Mathlib use `lake exe cache get && lake build`.
LEAN ?= $(shell command -v lean || echo $(HOME)/.elan/bin/lean)
OUT := .lake/direct
EMPTY :=
SPACE := $(EMPTY) $(EMPTY)
LIBS := $(subst $(SPACE),:,$(wildcard $(LEAN_PACKAGE_DIR)/*/.lake/build/lib/lean))
FLAGS := -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 $(if $(WERROR),-DwarningAsError=true)
MODULES := $(patsubst ErdosHajnal/%.lean,%,$(wildcard ErdosHajnal/*.lean ErdosHajnal/Construction/*.lean))
o = $(patsubst %,$(OUT)/ErdosHajnal/%.olean,$(1))

all: $(call o,$(MODULES))
$(OUT)/ErdosHajnal/%.olean: ErdosHajnal/%.lean
	@test -n "$(LEAN_PACKAGE_DIR)" || { echo "set LEAN_PACKAGE_DIR"; exit 1; }
	@mkdir -p $(@D)
	@LEAN_PATH="$(OUT):$(LIBS)" "$(LEAN)" "+$$(cat lean-toolchain)" $(FLAGS) -o $@ $<
	@echo "built $*"
$(call o,Host): $(call o,ConstructionStatement)
$(call o,Rates): $(call o,Host Cut)
$(call o,Directed Multicolour): $(call o,Statement Rates)
$(call o,Construction/Words): $(call o,Construction/Counting)
$(call o,Construction/Comparison): $(call o,Construction/Dependency)
$(call o,Construction/Extraction): $(call o,Construction/Spread Construction/Words)
$(call o,ConstructionProof): $(call o,ConstructionStatement Construction/Comparison Construction/Extraction Construction/Roles)
$(call o,Main): $(call o,ConstructionProof Directed Multicolour)
$(call o,Audit): $(call o,Main)
.PHONY: all
