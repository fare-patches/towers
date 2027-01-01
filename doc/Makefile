# Build the paper with Racket and LaTeX. Output goes to build/.
.PHONY: all pdf tex clean
all: pdf
pdf: build/slack.pdf
tex: build/slack.tex

build/slack.pdf: slack.scrbl build/references.bib
	scribble --dest build --pdf $<
build/slack.tex: slack.scrbl build/references.bib
	scribble --dest build --latex $<

# Scribble rejects page ranges with article numbers, such as 49:1--49:28.
build/references.bib: ../towers.bib
	mkdir -p build
	sed '/^ *pages={[0-9]*:/d' $< > $@
clean:
	rm -rf build compiled
