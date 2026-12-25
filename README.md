# Five-Party Golden-Ratio Pentagram Law, Metric-Tree Blindness, and Free Semiring Generation in Tensor Restriction

**Ainders Math Lab (`ainders.dk`)** · Version `1.0.0`

Over any field $k$ and for each integer $q\ge2$, let $S_q$ and $T_q$ be the coherent sums of the six even and six odd Hamiltonian cycle tensors of $K_5$.

- **Grouping and trees.** Their restriction classes agree under all 51 non-discrete partitions, including the 50 groupings with two to four blocks. Equality of polynomial classes after every such grouping is equivalent to equality after $01|23|4$ alone and to $P(Z,Z)=Q(Z,Z)$. The maximum cycle lengths of the two parities agree on every tree metric, ultrametric and line placement.
- **Rates.** The two exact restriction rates agree and are strictly below one for each $q\ge2$. A three-mode Fourier sum of squares gives the sharp comparison behind their common limit $(2+\sqrt5)/5\approx0.8472135955$ as $q\to\infty$.
- **Freeness and catalysts.** Before grouping, the pair freely generates a copy of $\mathbb N[X,Y]$. For each field one spectral point separates all rational polynomials at every $q\ge2$. For every $n\ge1$, common summand $D$ and nonzero catalyst $C$, neither $(S_q^{\otimes n}\oplus D)\otimes C$ nor $(T_q^{\otimes n}\oplus D)\otimes C$ restricts to the other.

[The paper](PAPER.md) gives the statements, proofs and verification inventory. [Attribution](AUTHORS.md) and the [MIT license](LICENSE) accompany the release.

## Replaying the release

The two Python checks need only Python 3.9 or later and its standard library. Run the following from the bundle root.

```bash
shasum -a 256 -c receipts/SHA256SUMS.txt
python3 -O -E -B python/verify_pentagram_c5.py
python3 -O -E -B python/verify_semiring.py
```

The Lean build includes all 28 companion sources in `lean/deps/`. It needs Bash, Git, Lean `4.34.1` and a prepared Lake project with the following dependencies.

- `OAI` must point to `lean/OAI` of [openai/math at `0a7d702ba75db81ba09de7600adeefcd637588c1`](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean). Use the pinned project's compatibility patches.
- `.lake/packages/mathlib` must be at `d13f23b723b8a846827a245b89c10fc7d3f11612`. The script checks the Git revisions and tracked source changes for both trees.
- Prebuild the imported OAI modules, including `OAI.Hierarchy.Flat` for `--plane`. If `OAI.Computability.VPVNP.FlatteningWires` is missing, the script builds that target in the Lake project.

Set `OAI_HARNESS` to the Lake project directory if it differs from the default `$HOME/openai-math-lab/oai_v4341/plane_harness`. The verifier runs both Python suites and builds Lean sources in a fresh temporary directory with warnings as errors. To compare a full replay with the supplied log, use

```bash
log="$(mktemp)"
SAVE_AXIOM_LOG="$log" bash scripts/verify_all.sh --plane &&
  cmp "$log" receipts/lean_87_unconditional.stdout
```

The 19 core modules emit 83 selected `#print axioms` receipts. `--plane` adds `lean/UnconditionalClose.lean`, which checks the imported plane theorem and three local closure theorems for **87 receipts in all**. Without `--plane`, compare with `receipts/lean_83_build.stdout`. `receipts/python_verify.stdout` records the two optimized Python runs. `receipts/leanchecker.stdout` lists all 48 module replays followed by six rechecks after comment corrections. The manifest covers every release file except itself.

## AI-Assisted Research & Verification Disclosure

This work was conducted by **Anders Houlberg** (Research Lead, Ainders Math Lab, Copenhagen, Denmark) using Ainders Math Lab's AI-assisted mathematical research and formal-verification workflow, covering literature analysis, search-heuristic engineering, formalization, code synthesis, and independent multi-model adversarial review. Every mathematical claim and certificate in this repository is independently machine-checked by formal proof kernels and/or deterministic external verifiers, and the human author takes full responsibility for the release.
