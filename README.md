# arxiv-2510-21499

Lean 4 formalization of universal nonnegative-integer positivity for G. Lusztig's equivariant K-theory modules and positivity of the new Weyl group representations attached to two-sided cells ([arXiv:2510.21499](https://arxiv.org/abs/2510.21499), v1 Conjecture 0.3 / v2 Section 7.5(c)).

## Summary

- **Universal equivariant K-theory positivity (`Arxiv251021499/EquivariantKTheory.lean`):** For every finite group `G`, finite left `G`-set `X`, and normal subgroup pair `H <= H' <= G` (with no commutativity assumption on `G` or `H'/H`), twisting `H`-equivariant complex vector bundles by `H'`-conjugation induces an action of `H'/H` permuting the canonical basis of `K_H(X)` and intertwining left convolution by `K_G(X x X)`. On the resulting `(H'/H)`-orbit-sum basis of `(C tensor_Z K_H(X))^{H'}`, every canonical basis element of `A_G(X) = C tensor_Z K_G(X x X)` acts by a matrix over `Z_{>= 0}`, an equivariant trace identity identifies this module with `E_{H, H'}(X)` (`lusztigNewModule_integrallyPositive`, `lusztigNewModule_positive`), and `|H'| * dim_C E_{H, H'}(X)` equals the number of triples `(a, z, x) in H x H' x X` with `a * z = z * a` and `a . x = z . x = x` (`card_mul_finrank_lusztigNewModule`). Built from first principles on three Mathlib imports, including the equivariant Artin-Wedderburn isomorphism (`artinWedderburnHom_bijective`), special, constructible, finite-abelian, `(Z/2Z)^d`, and based-algebra pullback corollaries, and verification across all `43` subgroup pairs in `Theta_c` spanning all seven exceptional Weyl-group cell families (`exceptionalTheta_all_integrallyPositive`, including `H_{32} / H_{2111} = S_3` in type `E_8` and `(A_n, S_n)` for all `n >= 0`).
- **Direct type-`G_2` resolution and non-special converse (`Arxiv251021499.lean`):** Constructs `W(G_2)`, its generic Iwahori-Hecke algebra over `Z[v, v^{-1}]`, its Kazhdan-Lusztig basis, `a`-function, structure constants `gamma_{x, y, z^{-1}}`, Duflo involutions, asymptotic algebra `J(W(G_2))`, direct basis-preserving isomorphism `J(W(G_2)) = C x A_{S_3}(X_{G_2}) x C` (`asymptoticHeckeG2_equiv_KGAlgebra`), and G. Lusztig's bijective algebra homomorphism `psi : C[W(G_2)] -> J(W(G_2))`, proving integral positivity of all new representations (`weylG2_all_newReps_integrallyPositive`) and non-positivity of all three non-special irreducible representations (`weylG2_nonSpecial_irred_not_positive`) without external input.
- **Scope note for types `F_4, E_6, E_7, E_8`:** Combining the formalized theorems `lusztigNewModule_integrallyPositive`, `exceptionalTheta_all_integrallyPositive`, and `basedTransport_lusztigNewModule_integrallyPositive` with the published based-algebra equivalence of R. Bezrukavnikov, M. Finkelberg, and V. Ostrik (*Israel J. Math.* 170 (2009), 207-234, Theorem 4) yields positivity of all new representations in `Mod_c(W)` for exceptional types `F_4, E_6, E_7, E_8` (Corollary 1.5 of [`paper/arxiv_2510_21499.pdf`](paper/arxiv_2510_21499.pdf)).

## Repository layout

- `Arxiv251021499/EquivariantKTheory.lean` -- equivariant K-theory convolution algebra, Artin-Wedderburn isomorphism, universal `Z_{>= 0}` positivity, abelian/transport corollaries, and all `43` exceptional cell pairs.
- `Arxiv251021499.lean` -- root library module and complete direct Iwahori-Hecke, Kazhdan-Lusztig, and `J(W(G_2))` formalization for type `G_2`.
- `Challenge.lean`, `Challenge/EquivariantKTheory.lean`, `Solution.lean`, `comparator.json` -- statement-only challenge module, solution wrapper, and comparator configuration for all `93` challenge theorems and supporting lemmas (including all `31` principal exported theorems).
- `paper/arxiv_2510_21499.tex`, `paper/arxiv_2510_21499.pdf` -- companion mathematical exposition.
- `formalization.yaml` -- Palomar `v0.4` formalization metadata.

## Build and verify

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

## Submission

Palomar registry submission form: https://submit.palomar-registry.org/

## License

Apache-2.0 (see [`LICENSE`](LICENSE)).
