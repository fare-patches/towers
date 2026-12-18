AGDA ?= agda

.PHONY: check Towers/Everything.agda
check: Towers/Everything.agda
	$(AGDA) -W error $<

# Regenerate on every check so additions and deletions both take effect.
Towers/Everything.agda:
	@set -e; tmp=$$(mktemp "$@.XXXXXX"); trap 'rm -f "$$tmp"' EXIT; \
	  ./generate-everything.sh > "$$tmp"; \
	  cmp -s "$$tmp" "$@" || mv "$$tmp" "$@"
