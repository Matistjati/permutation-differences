# Permutation sums, witness counts and random insertion

This repository accompanies the paper [*Constructing permutations with prescribed differences in subquadratic time*](https://hexagonmath.org/abs/2612.12223v1) (hexagon:2612.12223) and contains

* the full Lean library in [lean](lean/README.md), with an [index of the numbered statements](lean/COVERAGE.md) in the paper,
* the C++ programs and all tests in [code](code/CODE.md),
* a small standalone Lean project for five selected statements, at the repository root and described below.

The library in `lean/` is a separate Lake project. Run its build commands from that directory. The ancillary files of the paper contain the same Lean files, most of them packed in `anc/lean/bundles` and recreated by `restore.py`.

The root script `scripts/check-lean-sources.py` checks the source rules of the Palomar registry. It passes for the small project alone, but reports the files in `lean/`, which do not use Lean's `module` header.

## The small project

[Challenge.lean](Challenge.lean) gives five statements with enough definitions to read them independently. [Solution.lean](Solution.lean) exposes the proofs, including the counting result from [ModularGame/Counting.lean](ModularGame/Counting.lean). The companion paper is *Constructing permutations with prescribed differences in subquadratic time*.

## The mathematics

Let the occurrences of a list be indexed by a finite set I. Let G be a finite abelian group of order n, with |I| = n. Values may repeat. A pair of permutations means two bijections from I onto G.

* **ordered_sums** proves Marshall Hall Jr.'s zero-sum criterion. Writing a list as the difference of two permutations is equivalent to writing it as their sum by negating one permutation.
* **insertion_certificate** says that an insertion at two distinct free sources preserves both injections. It identifies exactly the source that returns to the free set and counts successful predecessor lookups along the reversed path.
* **forced_completion** keeps all the old pairs when only one occurrence remains. Sum zero forces its last possible pair.
* **random_insertion_work** gives bounds of 2 n √n on the mean number of old arcs traversed and exp(−√n) on the probability of exceeding 5 n √n. Before taking a uniform ordered pair of distinct holes the algorithm may choose the next occurrence based on all previous draws. The finite decision trees evaluate expectations by averaging over the outgoing branches. Their terminal nodes have one occurrence left.
* **witness_count** proves that every zero-sum list of length n ≥ 2 has at least n! (n−1)! / (n−1)^(n−1) ordered witnesses. For a fixed insertion order there are n! (n−1)! histories. A witness and at most n−1 choices at each backward step determine a history.

The first result is classical. Our proofs use the previous insertion and reflection arguments described in [formalization.yaml](formalization.yaml), which also records the automation, references and review status. The quantitative traversal analysis and witness inequality are the research claims in this deposit. It covers neither machine costs nor the faster algorithms of the paper. The full companion Lean project includes additional results.

## Reproducing the check

Use elan, Git, Python 3, Ruby, and a Linux installation with working bubblewrap. The first run downloads pinned dependencies. From this directory run

```sh
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
lake exe cache get
lake build
SKIP_CACHE=1 bash scripts/verify-comparator.sh
```

The five warnings in Challenge are intentional. Each statement there has a placeholder. No proof in Solution or its imported project modules contains a placeholder. The Comparator runs with its sandbox enabled, compares the declarations, checks their axiom dependencies and replays the proofs using the bundled Lean, NanoDa and con-ron kernels. The only permitted axioms are propext, Classical.choice and Quot.sound. A local pass gives evidence of formal validity. The correspondence of the statements to the paper still requires mathematical review.

The checking scripts and Apache 2.0 licence file come from [PalomarTemplate at 40509cb5](https://github.com/PalomarRegistry/PalomarTemplate/tree/40509cb5b9a2721d6b662ad4f44dcb59e1b7d3b6). We added the option to skip a repeated download to the verification script. The default still requests the Mathlib cache. This is a standalone project with all project-specific proof sources included.
