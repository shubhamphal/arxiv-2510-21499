/-
Copyright (c) 2026 Shubham Milind Phal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shubham Milind Phal, Gemini (Google DeepMind)
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Integral positivity for equivariant `K`-theory modules and Weyl group representations

We prove an unconditional nonnegative-integer positivity theorem for the complexified equivariant
`K`-theory convolution algebra `ℂ ⊗_ℤ K_G(X × X)` attached to any finite group `G` and finite
`G`-set `X`, relative to its canonical basis of classes of irreducible `G`-equivariant complex
vector bundles on `X × X` (G. Lusztig, arXiv:2510.21499, Section 0.1(a), Conjecture 0.3 of v1, and
Section 7.5(c) of v2):

* **Sections 1–3 (`ComplexRep`, `EquivBundle`, `KGRing`, `KGAlgebra`, `artinWedderburnHom`)**:
  Self-contained complex representation theory of finite groups, `G`-equivariant complex vector
  bundles, the Grothendieck convolution algebra `ℂ ⊗_ℤ K_G(X × X)` with its canonical basis
  `canonicalBasisSet G X`, and the explicit Artin-Wedderburn isomorphism with
  `∏_{(a, ρ) ∈ M(G)} End_ℂ(Hom_{Z_G(a)}(ρ, ℂ[X^a]))`.
* **Section 4 (`LusztigNewModule`, `lusztigNewModule_integrallyPositive`,
  `lusztigNewModule_positive`, `card_mul_finrank_lusztigNewModule`)**:
  For every finite group `G`, finite `G`-set `X`, and normal subgroup pair `H ⊴ H' ≤ G` (including
  non-abelian quotients `H'/H`), Lusztig's module `E_{H, H'}(X)` admits a finite `ℂ`-basis (the
  `(H'/H)`-orbit-sum basis on `(ℂ ⊗_ℤ K_H(X))^{H'/H}`) in which every element of
  `canonicalBasisSet G X` acts by a matrix with entries in `ℕ = ℤ_{≥ 0}`, together with the closed
  commuting-triple dimension formula, special `(1, G)`, constructible `(H, H)`, finite-abelian, and
  `(ℤ/2ℤ)^d` positivity (arXiv:2510.21499, Sections 0.2, 4.7, 6.3, 6.4, 7.5), and based-algebra
  positivity transport and the nonnegative real trace criterion (Section 7.3(a)).
* **Section 5 (`ExceptionalFamily`, `exceptionalTheta_all_integrallyPositive`)**:
  Instantiation across all seven exceptional Weyl-group two-sided cell families (`G_c = S_n`,
  `1 ≤ n ≤ 5`) and all 43 normal subgroup pairs `(H, H') ∈ Θ_c` of G. Lusztig, Represent. Theory
  23 (2019), 439–461, Sections 3.2–3.11 (including the non-abelian quotient
  `H_{32} / H_{2111} ≃* S_3` in type `E_8`), together with alternating pairs `(A_n, S_n)` beyond
  `Θ_c`. Combined with the published basis-preserving equivalence
  `J_c ≃ ℂ ⊗_ℤ K_{G_c}(X_c × X_c)` of R. Bezrukavnikov, M. Finkelberg, and V. Ostrik, Israel J.
  Math. 170 (2009), 207–234, Theorem 4, and `basedTransport_lusztigNewModule_positive`, this yields
  Section 7.5(c) for exceptional types `F_4, E_6, E_7, E_8`. The root module `Arxiv251021499.lean`
  proves Section 6: a self-contained direct resolution from the raw Iwahori-Hecke algebra,
  Kazhdan-Lusztig basis, and asymptotic algebra `J(W(G_2))` for exceptional type `G_2`, together
  with bijectivity of `ψ` and non-positivity of all three non-special irreducible representations.
-/

@[expose] public section
set_option maxSynthPendingDepth 3
namespace Arxiv251021499

open scoped TensorProduct
@[instance 2000] theorem instNZ3 : NeZero 3 := Nat.instNeZeroSucc
/-! ### Section 1. Finite-dimensional complex representations of finite groups -/
@[instance 2000] theorem instNZ5 : NeZero 5 := Nat.instNeZeroSucc
/-- A finite-dimensional complex representation of a group `G`. -/
structure ComplexRep (G : Type*) [Group G] where
  /-- Underlying complex vector space. -/
  space : Type
  /-- Additive commutative group structure on `space`. -/
  instAddCommGroup : AddCommGroup space
  /-- Complex vector space structure on `space`. -/
  instModule : Module ℂ space
  /-- Finite-dimensionality of `space` over `ℂ`. -/
  instFinite : Module.Finite ℂ space
  /-- Group homomorphism giving the `ℂ`-linear action of `G` on `space`. -/
  rho : G →* (space →ₗ[ℂ] space)

instance complexRepAddCommGroup {G : Type*} [Group G] (V : ComplexRep G) :
    AddCommGroup V.space :=
  V.instAddCommGroup

instance complexRepModule {G : Type*} [Group G] (V : ComplexRep G) :
    Module ℂ V.space :=
  V.instModule

instance complexRepFinite {G : Type*} [Group G] (V : ComplexRep G) :
    Module.Finite ℂ V.space :=
  V.instFinite

/-- The complex vector space of `G`-equivariant linear maps `Hom_G(V, W)` realized as a submodule
of `V.space →ₗ[ℂ] W.space`. -/
def intertwinerSubmodule {G : Type*} [Group G] (V W : ComplexRep G) :
    Submodule ℂ (V.space →ₗ[ℂ] W.space) where
  carrier := {f | ∀ g : G, f.comp (V.rho g) = (W.rho g).comp f}
  zero_mem' g := (LinearMap.zero_comp (V.rho g)).trans (LinearMap.comp_zero (W.rho g)).symm
  add_mem' {f₁ f₂} h₁ h₂ g :=
    (LinearMap.add_comp (V.rho g) f₂ f₁).trans
      ((congrArg₂ (· + ·) (h₁ g) (h₂ g)).trans (LinearMap.comp_add f₁ f₂ (W.rho g)).symm)
  smul_mem' c {f} hf g :=
    (LinearMap.smul_comp c f (V.rho g)).trans
      ((congrArg (c • ·) (hf g)).trans (LinearMap.comp_smul (W.rho g) c f).symm)

/-- A `G`-equivariant linear isomorphism between two complex representations of `G`. -/
structure ComplexRepEquiv {G : Type*} [Group G] (V W : ComplexRep G) where
  /-- Underlying `ℂ`-linear equivalence. -/
  toLinearEquiv : V.space ≃ₗ[ℂ] W.space
  /-- Equivariance with respect to every `g : G`. -/
  map_rho : ∀ (g : G) (v : V.space), toLinearEquiv (V.rho g v) = W.rho g (toLinearEquiv v)

/-- Identity isomorphism on a complex representation. -/
def ComplexRepEquiv.refl {G : Type*} [Group G] (V : ComplexRep G) : ComplexRepEquiv V V where
  toLinearEquiv := LinearEquiv.refl ℂ V.space
  map_rho _ _ := rfl

/-- Inverse of an isomorphism of complex representations. -/
def ComplexRepEquiv.symm {G : Type*} [Group G] {V W : ComplexRep G}
    (e : ComplexRepEquiv V W) : ComplexRepEquiv W V where
  toLinearEquiv := e.toLinearEquiv.symm
  map_rho g w :=
    e.toLinearEquiv.injective
      ((e.toLinearEquiv.apply_symm_apply _).trans
        ((e.map_rho g (e.toLinearEquiv.symm w)).trans
          (congrArg (W.rho g) (e.toLinearEquiv.apply_symm_apply w))).symm)

/-- Composition of isomorphisms of complex representations. -/
def ComplexRepEquiv.trans {G : Type*} [Group G] {U V W : ComplexRep G}
    (e₁ : ComplexRepEquiv U V) (e₂ : ComplexRepEquiv V W) : ComplexRepEquiv U W where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_rho g u := (congrArg e₂.toLinearEquiv (e₁.map_rho g u)).trans (e₂.map_rho g _)

/-- A complex representation `V` of `G` is irreducible if it is nonzero and its only `G`-invariant
submodules are `⊥` and `⊤`. -/
def ComplexRep.IsIrreducible {G : Type*} [Group G] (V : ComplexRep G) : Prop :=
  Nontrivial V.space ∧
    ∀ U : Submodule ℂ V.space, (∀ (g : G), ∀ u ∈ U, V.rho g u ∈ U) → U = ⊥ ∨ U = ⊤

/-- The character `χ_V(g) = tr(ρ_V(g))` of a finite-dimensional complex representation `V`. -/
noncomputable def ComplexRep.character {G : Type*} [Group G] (V : ComplexRep G) (g : G) : ℂ :=
  LinearMap.trace ℂ V.space (V.rho g)

/-- The trivial one-dimensional complex representation of `G`. -/
def ComplexRep.trivial (G : Type*) [Group G] : ComplexRep G where
  space := ℂ
  instAddCommGroup := inferInstance
  instModule := inferInstance
  instFinite := inferInstance
  rho :=
    { toFun := fun _ => LinearMap.id
      map_one' := rfl
      map_mul' := fun _ _ => rfl }

/-- The one-dimensional complex representation attached to a character `χ : G →* ℂˣ`. -/
def ComplexRep.ofChar {G : Type*} [Group G] (χ : G →* ℂˣ) : ComplexRep G where
  space := ℂ
  instAddCommGroup := inferInstance
  instModule := inferInstance
  instFinite := inferInstance
  rho :=
    { toFun := fun g => ((χ g : ℂˣ) : ℂ) • LinearMap.id
      map_one' :=
        LinearMap.ext fun z =>
          (congrArg (· * z) (congrArg Units.val χ.map_one)).trans (one_mul z)
      map_mul' := fun g h =>
        LinearMap.ext fun z =>
          (congrArg (· * z) (congrArg Units.val (χ.map_mul g h))).trans (mul_assoc _ _ z) }

/-- Isomorphism setoid on irreducible finite-dimensional complex representations of `G`. -/
def irredRepSetoid (G : Type*) [Group G] : Setoid {V : ComplexRep G // V.IsIrreducible} where
  r V W := Nonempty (ComplexRepEquiv V.1 W.1)
  iseqv :=
    { refl := fun V => ⟨ComplexRepEquiv.refl V.1⟩
      symm := fun ⟨e⟩ => ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩ }

/-- The set `Irr(G)` of isomorphism classes of irreducible finite-dimensional complex
representations of `G`. -/
def IrredRep (G : Type*) [Group G] :=
  Quotient (irredRepSetoid G)

/-- A chosen representative irreducible representation for a class `ρ : IrredRep G`. -/
noncomputable def IrredRep.rep {G : Type*} [Group G] (ρ : IrredRep G) : ComplexRep G :=
  (Quotient.out ρ).1

/-- The character `χ_ρ : G → ℂ` of an isomorphism class `ρ : IrredRep G`. -/
noncomputable def IrredRep.character {G : Type*} [Group G] (ρ : IrredRep G) (g : G) : ℂ :=
  Quotient.liftOn ρ (fun V => V.1.character g) fun V₁ V₂ ⟨e⟩ =>
    (LinearMap.trace_conj' (V₁.1.rho g) e.toLinearEquiv).symm.trans
      (congrArg (LinearMap.trace ℂ V₂.1.space)
        (LinearMap.ext fun w =>
          (e.map_rho g (e.toLinearEquiv.symm w)).trans
            (congrArg (V₂.1.rho g) (e.toLinearEquiv.apply_symm_apply w))))

/-- The degree `dim_ℂ ρ` of an irreducible representation class `ρ : IrredRep G`. -/
noncomputable def IrredRep.degree {G : Type*} [Group G] (ρ : IrredRep G) : ℕ :=
  Quotient.liftOn ρ (fun V => Module.finrank ℂ V.1.space) fun _ _ ⟨e⟩ =>
    LinearEquiv.finrank_eq e.toLinearEquiv

/-- The multiplicity `dim_ℂ Hom_G(ρ, W)` of `ρ : IrredRep G` in a representation `W`. -/
noncomputable def IrredRep.multiplicity {G : Type*} [Group G] (ρ : IrredRep G)
    (W : ComplexRep G) : ℕ :=
  Quotient.liftOn ρ (fun V => Module.finrank ℂ ↥(intertwinerSubmodule V.1 W)) fun _ _ ⟨e⟩ =>
    LinearEquiv.finrank_eq
      { toFun := fun f =>
          ⟨f.1.comp e.toLinearEquiv.symm.toLinearMap, fun g =>
            LinearMap.ext fun v₂ =>
              (congrArg f.1 (e.symm.map_rho g v₂)).trans
                (LinearMap.congr_fun (f.2 g) (e.toLinearEquiv.symm v₂))⟩
        invFun := fun f =>
          ⟨f.1.comp e.toLinearEquiv.toLinearMap, fun g =>
            LinearMap.ext fun v₁ =>
              (congrArg f.1 (e.map_rho g v₁)).trans
                (LinearMap.congr_fun (f.2 g) (e.toLinearEquiv v₁))⟩
        left_inv := fun f =>
          Subtype.ext (LinearMap.ext fun v₁ =>
            congrArg f.1 (e.toLinearEquiv.symm_apply_apply v₁))
        right_inv := fun f =>
          Subtype.ext (LinearMap.ext fun v₂ =>
            congrArg f.1 (e.toLinearEquiv.apply_symm_apply v₂))
        map_add' := fun _ _ => Subtype.ext rfl
        map_smul' := fun _ _ => Subtype.ext rfl }

/-- Trace of an idempotent linear endomorphism equals the dimension of its range. -/
private lemma trace_eq_finrank_range_of_idem {M : Type*} [AddCommGroup M] [Module ℂ M]
    [Module.Finite ℂ M] (P : M →ₗ[ℂ] M) (hP : P.comp P = P) :
    LinearMap.trace ℂ M P = (Module.finrank ℂ ↥(LinearMap.range P) : ℂ) := by
  let R := LinearMap.range P
  let K := LinearMap.ker P
  let e : (↥R × ↥K) ≃ₗ[ℂ] M :=
    { toFun := fun rk => rk.1.1 + rk.2.1
      invFun := fun m =>
        (⟨P m, ⟨m, rfl⟩⟩,
          ⟨m - P m, LinearMap.mem_ker.mpr
            ((map_sub P m (P m)).trans (sub_eq_zero.mpr (LinearMap.congr_fun hP m).symm))⟩)
      left_inv := fun ⟨⟨r, m, hm⟩, ⟨k, hk⟩⟩ => by
        have hPr : P r = r := by
          rw [← hm]
          exact LinearMap.congr_fun hP m
        have hPk : P k = 0 := hk
        apply Prod.ext <;> apply Subtype.ext
        · change P (r + k) = r
          rw [map_add, hPr, hPk, add_zero]
        · change r + k - P (r + k) = k
          rw [map_add, hPr, hPk, add_zero, add_sub_cancel_left]
      right_inv := fun m => add_sub_cancel (P m) m
      map_add' := fun a b => by
        change (a.1.1 + b.1.1) + (a.2.1 + b.2.1) = (a.1.1 + a.2.1) + (b.1.1 + b.2.1)
        abel
      map_smul' := fun c a => by
        change c • a.1.1 + c • a.2.1 = c • (a.1.1 + a.2.1)
        exact (smul_add c a.1.1 a.2.1).symm }
  let Q : (↥R × ↥K) →ₗ[ℂ] (↥R × ↥K) := LinearMap.prodMap LinearMap.id 0
  have hconj : e.symm.toLinearMap.comp (P.comp e.toLinearMap) = Q := by
    apply LinearMap.ext
    rintro ⟨⟨r, m, hm⟩, ⟨k, hk⟩⟩
    have hPr : P r = r := by
      rw [← hm]
      exact LinearMap.congr_fun hP m
    have hPk : P k = 0 := hk
    have h1 : P (r + k) = r := by rw [map_add, hPr, hPk, add_zero]
    have h2 : P (r + k) - P (P (r + k)) = 0 := by rw [h1, hPr, sub_self]
    have h1' : P (P (r + k)) = r := by rw [h1, hPr]
    exact Prod.ext (Subtype.ext h1') (Subtype.ext h2)
  have htr : LinearMap.trace ℂ M P = LinearMap.trace ℂ (↥R × ↥K) Q := by
    rw [← hconj]
    exact (LinearMap.trace_conj' P e.symm).symm
  rw [htr]
  have hQ : LinearMap.trace ℂ (↥R × ↥K) Q =
      LinearMap.trace ℂ ↥R LinearMap.id + LinearMap.trace ℂ ↥K (0 : ↥K →ₗ[ℂ] ↥K) :=
    LinearMap.trace_prodMap' LinearMap.id (0 : ↥K →ₗ[ℂ] ↥K)
  rw [hQ, LinearMap.trace_id, map_zero, add_zero]

/-- Trace of the two-sided composition map `f ↦ B ∘ₗ f ∘ₗ A` on `M →ₗ[ℂ] N`. -/
private lemma trace_prePostComp {M N : Type*} [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M]
    [AddCommGroup N] [Module ℂ N] [Module.Finite ℂ N] (A : M →ₗ[ℂ] M) (B : N →ₗ[ℂ] N) :
    LinearMap.trace ℂ (M →ₗ[ℂ] N)
      { toFun := fun f => B.comp (f.comp A)
        map_add' := fun f₁ f₂ => by ext x; simp
        map_smul' := fun c f => by ext x; simp } =
      LinearMap.trace ℂ M A * LinearMap.trace ℂ N B := by
  classical
  let bM := Module.finBasis ℂ M
  let bN := Module.finBasis ℂ N
  let ιM := Fin (Module.finrank ℂ M)
  let ιN := Fin (Module.finrank ℂ N)
  let e : (M →ₗ[ℂ] N) ≃ₗ[ℂ] Matrix ιN ιM ℂ := LinearMap.toMatrix bM bN
  let mA : Matrix ιM ιM ℂ := LinearMap.toMatrix bM bM A
  let mB : Matrix ιN ιN ℂ := LinearMap.toMatrix bN bN B
  let L : (M →ₗ[ℂ] N) →ₗ[ℂ] (M →ₗ[ℂ] N) :=
    { toFun := fun f => B.comp (f.comp A)
      map_add' := fun f₁ f₂ => by ext x; simp
      map_smul' := fun c f => by ext x; simp }
  let LM : Matrix ιN ιM ℂ →ₗ[ℂ] Matrix ιN ιM ℂ :=
    { toFun := fun X => mB * X * mA
      map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X => by simp [Matrix.mul_smul, Matrix.smul_mul] }
  have hconj : e.toLinearMap.comp (L.comp e.symm.toLinearMap) = LM := by
    ext X i j
    change LinearMap.toMatrix bM bN (B.comp ((e.symm X).comp A)) i j = (mB * X * mA) i j
    rw [LinearMap.toMatrix_comp bM bN bN, LinearMap.toMatrix_comp bM bM bN,
      e.apply_symm_apply, Matrix.mul_assoc]
  have htr1 : LinearMap.trace ℂ (M →ₗ[ℂ] N) L = LinearMap.trace ℂ (Matrix ιN ιM ℂ) LM := by
    rw [← hconj]
    exact (LinearMap.trace_conj' L e).symm
  rw [htr1]
  let bMat : Module.Basis (ιN × ιM) ℂ (Matrix ιN ιM ℂ) := Matrix.stdBasis ℂ ιN ιM
  rw [LinearMap.trace_eq_matrix_trace ℂ bMat LM, LinearMap.trace_eq_matrix_trace ℂ bM A,
    LinearMap.trace_eq_matrix_trace ℂ bN B]
  simp only [Matrix.trace, Matrix.diag]
  rw [Fintype.sum_prod_type]
  have hentry : ∀ (i : ιN) (j : ιM),
      LinearMap.toMatrix bMat bMat LM (i, j) (i, j) = mB i i * mA j j := by
    intro i j
    rw [LinearMap.toMatrix_apply]
    have h1 : bMat (i, j) = Matrix.single i j (1 : ℂ) :=
      Matrix.stdBasis_eq_single (R := ℂ) i j
    have h2 : LM (bMat (i, j)) = mB * Matrix.single i j (1 : ℂ) * mA := by
      change mB * bMat (i, j) * mA = _
      rw [h1]
    have hrepr : ∀ X : Matrix ιN ιM ℂ, (bMat.repr X) (i, j) = X i j := fun _ => rfl
    rw [h2, hrepr]
    simp only [Matrix.mul_apply, Matrix.single_apply]
    have hinner : ∀ k : ιM,
        (∑ l : ιN, mB i l * (if i = l ∧ j = k then (1 : ℂ) else 0)) =
          if j = k then mB i i else 0 := by
      intro k
      rw [Finset.sum_eq_single i]
      · by_cases hjk : j = k <;> simp [hjk]
      · intro l _ hli
        simp [hli.symm]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    simp_rw [hinner]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [hkj.symm]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  simp_rw [hentry, ← Finset.mul_sum]
  rw [← Finset.sum_mul, mul_comm]

/-- Fixed-point submodule `V^G` of a complex representation `V`. -/
private def fixedSubmodule {G : Type*} [Group G] (V : ComplexRep G) : Submodule ℂ V.space where
  carrier := {v | ∀ g : G, V.rho g v = v}
  zero_mem' g := map_zero (V.rho g)
  add_mem' {a b} ha hb g := by rw [map_add, ha g, hb g]
  smul_mem' c {a} ha g := by rw [map_smul, ha g]

/-- Dimension of `V^G` equals the averaged character `|G|⁻¹ ∑_{g ∈ G} χ_V(g)`. -/
private lemma finrank_fixedSubmodule {G : Type*} [Group G] [Fintype G] (V : ComplexRep G) :
    (Module.finrank ℂ ↥(fixedSubmodule V) : ℂ) =
      (Fintype.card G : ℂ)⁻¹ * ∑ g : G, V.character g := by
  have hG0 : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let P : V.space →ₗ[ℂ] V.space := (Fintype.card G : ℂ)⁻¹ • ∑ g : G, V.rho g
  have hshift : ∀ h : G, (V.rho h).comp P = P := by
    intro h
    ext v
    simp only [P, LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
    change V.rho h (V.rho g v) = V.rho (h * g) v
    rw [V.rho.map_mul]
    rfl
  have hrange : LinearMap.range P = fixedSubmodule V := by
    ext v
    constructor
    · rintro ⟨w, rfl⟩ g
      exact LinearMap.congr_fun (hshift g) w
    · intro hv
      refine ⟨v, ?_⟩
      simp only [P, LinearMap.smul_apply, LinearMap.sum_apply]
      have hsum : (∑ g : G, V.rho g v) = (Fintype.card G : ℂ) • v := by
        calc
          (∑ g : G, V.rho g v) = ∑ _g : G, v := Finset.sum_congr rfl fun g _ => hv g
          _ = Fintype.card G • v := by rw [Finset.sum_const, Finset.card_univ]
          _ = (Fintype.card G : ℂ) • v := (Nat.cast_smul_eq_nsmul ℂ _ v).symm
      rw [hsum, smul_smul, inv_mul_cancel₀ hG0, one_smul]
  have hP : P.comp P = P := by
    ext v
    have hmem : P v ∈ fixedSubmodule V := hrange ▸ ⟨v, rfl⟩
    have hsum : (∑ g : G, V.rho g (P v)) = (Fintype.card G : ℂ) • P v := by
      calc
        (∑ g : G, V.rho g (P v)) = ∑ _g : G, P v := Finset.sum_congr rfl fun g _ => hmem g
        _ = Fintype.card G • P v := by rw [Finset.sum_const, Finset.card_univ]
        _ = (Fintype.card G : ℂ) • P v := (Nat.cast_smul_eq_nsmul ℂ _ (P v)).symm
    have hPv : P (P v) = (Fintype.card G : ℂ)⁻¹ • ∑ g : G, V.rho g (P v) := by
      simp only [P, LinearMap.smul_apply, LinearMap.sum_apply]
    change P (P v) = P v
    rw [hPv, hsum, smul_smul, inv_mul_cancel₀ hG0, one_smul]
  rw [← hrange, ← trace_eq_finrank_range_of_idem P hP]
  simp only [P, map_smul, map_sum, smul_eq_mul, ComplexRep.character]

/-- Dimension of `Hom_G(V, W)` equals `|G|⁻¹ ∑_{g ∈ G} χ_W(g) χ_V(g⁻¹)`. -/
private lemma finrank_intertwinerSubmodule {G : Type*} [Group G] [Fintype G]
    (V W : ComplexRep G) :
    (Module.finrank ℂ ↥(intertwinerSubmodule V W) : ℂ) =
      (Fintype.card G : ℂ)⁻¹ * ∑ g : G, W.character g * V.character g⁻¹ := by
  let homRep : ComplexRep G :=
    { space := V.space →ₗ[ℂ] W.space
      instAddCommGroup := inferInstance
      instModule := inferInstance
      instFinite := inferInstance
      rho :=
        { toFun := fun g =>
            { toFun := fun f => (W.rho g).comp (f.comp (V.rho g⁻¹))
              map_add' := fun _ _ => by ext x; simp
              map_smul' := fun _ _ => by ext x; simp }
          map_one' := by ext f x; simp [V.rho.map_one, W.rho.map_one]
          map_mul' := fun g h => by
            ext f x
            simp [mul_inv_rev, V.rho.map_mul, W.rho.map_mul] } }
  have heq : intertwinerSubmodule V W = fixedSubmodule homRep := by
    ext f
    constructor
    · intro hf g
      ext v
      change W.rho g (f (V.rho g⁻¹ v)) = f v
      rw [← LinearMap.comp_apply, ← hf g, LinearMap.comp_apply, ← Module.End.mul_apply,
        ← V.rho.map_mul, mul_inv_cancel, V.rho.map_one, Module.End.one_apply]
    · intro hf g
      ext v
      have hfg := LinearMap.congr_fun (hf g) (V.rho g v)
      change W.rho g (f (V.rho g⁻¹ (V.rho g v))) = f (V.rho g v) at hfg
      rw [← Module.End.mul_apply, ← V.rho.map_mul, inv_mul_cancel, V.rho.map_one,
        Module.End.one_apply] at hfg
      exact hfg.symm
  rw [heq, finrank_fixedSubmodule homRep]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  change LinearMap.trace ℂ (V.space →ₗ[ℂ] W.space) (homRep.rho g) =
    W.character g * V.character g⁻¹
  exact (trace_prePostComp (V.rho g⁻¹) (W.rho g)).trans (mul_comm _ _)

/-- Restriction of a representation to a `G`-invariant submodule. -/
private def subRep {G : Type*} [Group G] (V : ComplexRep G) (U : Submodule ℂ V.space)
    (hU : ∀ (g : G), ∀ u ∈ U, V.rho g u ∈ U) : ComplexRep G where
  space := ↥U
  instAddCommGroup := inferInstance
  instModule := inferInstance
  instFinite := inferInstance
  rho :=
    { toFun := fun g => (V.rho g).restrict (hU g)
      map_one' := by ext u; simp [V.rho.map_one]
      map_mul' := fun g h => by ext u; simp [V.rho.map_mul] }

/-- Maschke's theorem for finite-dimensional complex representations of a finite group: every
`G`-invariant submodule admits a `G`-invariant complement. -/
private lemma exists_invariant_compl {G : Type*} [Group G] [Finite G] (V : ComplexRep G)
    (U : Submodule ℂ V.space) (hU : ∀ (g : G), ∀ u ∈ U, V.rho g u ∈ U) :
    ∃ W : Submodule ℂ V.space, (∀ (g : G), ∀ w ∈ W, V.rho g w ∈ W) ∧ IsCompl U W := by
  let _ : Fintype G := Fintype.ofFinite G
  have hG0 : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rcases Submodule.exists_isCompl U with ⟨W₀, hUW₀⟩
  let eUW : (↥U × ↥W₀) ≃ₗ[ℂ] V.space := Submodule.prodEquivOfIsCompl U W₀ hUW₀
  let π₀ : V.space →ₗ[ℂ] V.space :=
    U.subtype.comp ((LinearMap.fst ℂ ↥U ↥W₀).comp eUW.symm.toLinearMap)
  have hπ₀_mem : ∀ v : V.space, π₀ v ∈ U := fun v => (eUW.symm v).1.2
  have hπ₀_id : ∀ u ∈ U, π₀ u = u := fun u hu => by
    have he : eUW (⟨u, hu⟩, 0) = u := add_zero u
    change (eUW.symm u).1.1 = u
    conv_lhs => rw [← he, eUW.symm_apply_apply]
  let π : V.space →ₗ[ℂ] V.space :=
    (Fintype.card G : ℂ)⁻¹ • ∑ g : G, (V.rho g).comp (π₀.comp (V.rho g⁻¹))
  have hπ_mem : ∀ v : V.space, π v ∈ U := fun v => by
    simp only [π, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.coe_comp,
      Function.comp_apply]
    exact U.smul_mem _ (U.sum_mem fun g _ => hU g _ (hπ₀_mem _))
  have hπ_id : ∀ u ∈ U, π u = u := by
    intro u hu
    have hterm : ∀ g : G, V.rho g (π₀ (V.rho g⁻¹ u)) = u := fun g => by
      rw [hπ₀_id _ (hU g⁻¹ u hu), ← Module.End.mul_apply, ← V.rho.map_mul,
        mul_inv_cancel, V.rho.map_one, Module.End.one_apply]
    simp only [π, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.coe_comp,
      Function.comp_apply]
    have hs : (∑ g : G, V.rho g (π₀ (V.rho g⁻¹ u))) = (Fintype.card G : ℂ) • u := by
      calc
        (∑ g : G, V.rho g (π₀ (V.rho g⁻¹ u))) = ∑ _g : G, u :=
          Finset.sum_congr rfl fun g _ => hterm g
        _ = Fintype.card G • u := by rw [Finset.sum_const, Finset.card_univ]
        _ = (Fintype.card G : ℂ) • u := (Nat.cast_smul_eq_nsmul ℂ _ u).symm
    rw [hs, smul_smul, inv_mul_cancel₀ hG0, one_smul]
  have hπ_eq : ∀ h : G, π.comp (V.rho h) = (V.rho h).comp π := by
    intro h
    ext v
    simp only [π, LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun g => ?_
    have h1 : V.rho g⁻¹ (V.rho h v) = V.rho (h⁻¹ * g)⁻¹ v := by
      rw [← Module.End.mul_apply, ← V.rho.map_mul, mul_inv_rev, inv_inv]
    have h2 : V.rho h (V.rho (h⁻¹ * g) (π₀ (V.rho (h⁻¹ * g)⁻¹ v))) =
        V.rho g (π₀ (V.rho (h⁻¹ * g)⁻¹ v)) := by
      rw [← Module.End.mul_apply, ← V.rho.map_mul, mul_inv_cancel_left]
    simp only [Equiv.coe_mulLeft]
    rw [h1, h2]
  refine ⟨LinearMap.ker π, ?_, ?_⟩
  · intro g w hw
    simp only [LinearMap.mem_ker] at hw ⊢
    rw [← LinearMap.comp_apply, hπ_eq g, LinearMap.comp_apply, hw, map_zero]
  · refine IsCompl.of_eq ?_ ?_
    · ext x
      simp only [Submodule.mem_inf, LinearMap.mem_ker, Submodule.mem_bot]
      refine ⟨fun ⟨hxU, hxK⟩ => by rw [← hπ_id x hxU, hxK], fun hx => ?_⟩
      rw [hx]
      exact ⟨U.zero_mem, map_zero π⟩
    · ext x
      simp only [Submodule.mem_sup, Submodule.mem_top, iff_true]
      refine ⟨π x, hπ_mem x, x - π x, ?_, add_sub_cancel _ _⟩
      simp only [LinearMap.mem_ker, map_sub, hπ_id (π x) (hπ_mem x), sub_self]

/-- Schur's lemma over `ℂ`: for irreducible `V, W`, `dim_ℂ Hom_G(V, W)` is `1` if `V ≅ W` and `0`
otherwise, and every endomorphism of `V` is scalar. -/
private lemma schur_scalar {G : Type*} [Group G] {V : ComplexRep G} (hV : V.IsIrreducible)
    (f : V.space →ₗ[ℂ] V.space) (hf : f ∈ intertwinerSubmodule V V) :
    ∃ c : ℂ, f = c • LinearMap.id := by
  have : Nontrivial V.space := hV.1
  rcases Module.End.exists_eigenvalue f with ⟨c, hc⟩
  let K : Submodule ℂ V.space := LinearMap.ker (f - c • LinearMap.id)
  have hKinv : ∀ (g : G), ∀ u ∈ K, V.rho g u ∈ K := by
    intro g u hu
    simp only [K, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply] at hu ⊢
    have hfg := LinearMap.congr_fun (hf g) u
    change f (V.rho g u) = V.rho g (f u) at hfg
    rw [hfg, ← map_smul, ← map_sub, hu, map_zero]
  have hKne : K ≠ ⊥ := by
    rcases hc.exists_hasEigenvector with ⟨v₀, hv₀⟩
    intro hbot
    apply hv₀.2
    have hmem : v₀ ∈ K := by
      simp only [K, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply, hv₀.apply_eq_smul, sub_self]
    exact (Submodule.mem_bot ℂ).mp (hbot ▸ hmem)
  rcases hV.2 K hKinv with hbot | htop
  · exact False.elim (hKne hbot)
  · refine ⟨c, LinearMap.ext fun v => ?_⟩
    have hv : v ∈ K := htop ▸ Submodule.mem_top
    exact sub_eq_zero.mp hv

private lemma finrank_intertwiner_irred {G : Type*} [Group G] {V W : ComplexRep G}
    (hV : V.IsIrreducible) (hW : W.IsIrreducible) [Decidable (Nonempty (ComplexRepEquiv V W))] :
    Module.finrank ℂ ↥(intertwinerSubmodule V W) =
      if Nonempty (ComplexRepEquiv V W) then 1 else 0 := by
  by_cases hiso : Nonempty (ComplexRepEquiv V W)
  · rw [if_pos hiso]
    rcases hiso with ⟨e⟩
    have he_mem : e.toLinearEquiv.toLinearMap ∈ intertwinerSubmodule V W := fun g =>
      LinearMap.ext fun v => e.map_rho g v
    let spanMap : ℂ →ₗ[ℂ] ↥(intertwinerSubmodule V W) :=
      { toFun := fun c => c • ⟨e.toLinearEquiv.toLinearMap, he_mem⟩
        map_add' := fun a b => add_smul a b _
        map_smul' := fun a b => by
          change (a * b) • _ = a • b • _
          exact mul_smul a b _ }
    have hbij : Function.Bijective spanMap := by
      refine ⟨fun c₁ c₂ h => ?_, fun ⟨f, hf⟩ => ?_⟩
      · have : Nontrivial V.space := hV.1
        rcases exists_ne (0 : V.space) with ⟨v, hv⟩
        have hsub : (c₁ - c₂) • e.toLinearEquiv v = 0 := by
          have hv1 := LinearMap.congr_fun (congrArg Subtype.val h) v
          change c₁ • e.toLinearEquiv v = c₂ • e.toLinearEquiv v at hv1
          rw [sub_smul, hv1, sub_self]
        have hev : e.toLinearEquiv v ≠ 0 := fun h0 =>
          hv (e.toLinearEquiv.injective (h0.trans (map_zero e.toLinearEquiv).symm))
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hev)
      · have hcomp : e.toLinearEquiv.symm.toLinearMap.comp f ∈ intertwinerSubmodule V V := by
          intro g
          ext v
          have hfv : f (V.rho g v) = W.rho g (f v) := LinearMap.congr_fun (hf g) v
          change e.symm.toLinearEquiv (f (V.rho g v)) = V.rho g (e.symm.toLinearEquiv (f v))
          rw [hfv]
          exact e.symm.map_rho g (f v)
        rcases schur_scalar hV _ hcomp with ⟨c, hc⟩
        refine ⟨c, Subtype.ext (LinearMap.ext fun v => ?_)⟩
        have hcv := congrArg e.toLinearEquiv (LinearMap.congr_fun hc v)
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
          e.toLinearEquiv.apply_symm_apply, LinearMap.smul_apply, LinearMap.id_apply,
          map_smul] at hcv
        exact hcv.symm
    exact (LinearEquiv.ofBijective spanMap hbij).symm.finrank_eq.trans (Module.finrank_self ℂ)
  · rw [if_neg hiso]
    have hsub : Subsingleton ↥(intertwinerSubmodule V W) := by
      refine Subsingleton.intro fun ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ => Subtype.ext (sub_eq_zero.mp ?_)
      let d := f₁ - f₂
      have hd : d ∈ intertwinerSubmodule V W := (intertwinerSubmodule V W).sub_mem hf₁ hf₂
      by_contra hne
      have hker_inv : ∀ (g : G), ∀ u ∈ LinearMap.ker d, V.rho g u ∈ LinearMap.ker d := by
        intro g u hu
        simp only [LinearMap.mem_ker] at hu ⊢
        rw [← LinearMap.comp_apply, hd g, LinearMap.comp_apply, hu, map_zero]
      have hran_inv : ∀ (g : G), ∀ w ∈ LinearMap.range d, W.rho g w ∈ LinearMap.range d := by
        rintro g _ ⟨u, rfl⟩
        exact ⟨V.rho g u, LinearMap.congr_fun (hd g) u⟩
      have hker : LinearMap.ker d = ⊥ := by
        rcases hV.2 _ hker_inv with h | h
        · exact h
        · exfalso
          refine hne (LinearMap.ext fun v => ?_)
          exact LinearMap.mem_ker.mp (h ▸ Submodule.mem_top)
      have hran : LinearMap.range d = ⊤ := by
        rcases hW.2 _ hran_inv with h | h
        · exfalso
          refine hne (LinearMap.ext fun v => ?_)
          have hmem : d v ∈ LinearMap.range d := ⟨v, rfl⟩
          rw [h] at hmem
          exact (Submodule.mem_bot ℂ).mp hmem
        · exact h
      let eqv : V.space ≃ₗ[ℂ] W.space :=
        LinearEquiv.ofBijective d
          ⟨LinearMap.ker_eq_bot.mp hker, LinearMap.range_eq_top.mp hran⟩
      exact hiso ⟨{ toLinearEquiv := eqv, map_rho := fun g v => LinearMap.congr_fun (hd g) v }⟩
    exact Module.finrank_zero_of_subsingleton

/-- Schur's first orthogonality relation for irreducible characters of a finite group `G`. -/
theorem irredRep_first_orthogonality {G : Type*} [Group G] [Fintype G] [DecidableEq (IrredRep G)]
    (ρ σ : IrredRep G) :
    (Fintype.card G : ℂ)⁻¹ * ∑ g : G, σ.character g * ρ.character g⁻¹ =
      if ρ = σ then 1 else 0 := by
  classical
  refine Quotient.inductionOn₂ ρ σ fun V W => ?_
  have h1 := finrank_intertwinerSubmodule V.1 W.1
  rw [finrank_intertwiner_irred V.2 W.2] at h1
  have hiff : Nonempty (ComplexRepEquiv V.1 W.1) ↔
      (Quotient.mk (irredRepSetoid G) V : IrredRep G) = Quotient.mk (irredRepSetoid G) W :=
    ⟨fun h => Quotient.sound h, fun h => Quotient.exact h⟩
  by_cases h : Nonempty (ComplexRepEquiv V.1 W.1)
  · rw [if_pos h, Nat.cast_one] at h1
    exact h1.symm.trans (if_pos (hiff.mp h)).symm
  · rw [if_neg h, Nat.cast_zero] at h1
    exact h1.symm.trans (if_neg (mt hiff.mpr h)).symm

/-- Direct sum of two complex representations. -/
private def directSumRep {G : Type*} [Group G] (V W : ComplexRep G) : ComplexRep G where
  space := V.space × W.space
  instAddCommGroup := inferInstance
  instModule := inferInstance
  instFinite := inferInstance
  rho :=
    { toFun := fun g => LinearMap.prodMap (V.rho g) (W.rho g)
      map_one' := by ext x <;> simp [V.rho.map_one, W.rho.map_one]
      map_mul' := fun g h => by ext x <;> simp [V.rho.map_mul, W.rho.map_mul] }

/-- Finite indexed direct sum of complex representations. -/
private def piRep {G : Type*} [Group G] {ι : Type} [Fintype ι] (F : ι → ComplexRep G) :
    ComplexRep G where
  space := ∀ i : ι, (F i).space
  instAddCommGroup := inferInstance
  instModule := inferInstance
  instFinite := inferInstance
  rho :=
    { toFun := fun g =>
        { toFun := fun f i => (F i).rho g (f i)
          map_add' := fun f₁ f₂ => funext fun i => map_add ((F i).rho g) (f₁ i) (f₂ i)
          map_smul' := fun c f => funext fun i => map_smul ((F i).rho g) c (f i) }
      map_one' := by
        ext f i
        change (F i).rho 1 (f i) = f i
        rw [(F i).rho.map_one]
        rfl
      map_mul' := fun g h => by
        ext f i
        change (F i).rho (g * h) (f i) = (F i).rho g ((F i).rho h (f i))
        rw [(F i).rho.map_mul]
        rfl }

private lemma piRep_character {G : Type*} [Group G] {ι : Type} [Fintype ι]
    (F : ι → ComplexRep G) (g : G) :
    (piRep F).character g = ∑ i : ι, (F i).character g := by
  classical
  let fG : (∀ i : ι, (F i).space) →ₗ[ℂ] (∀ i : ι, (F i).space) :=
    { toFun := fun f i => (F i).rho g (f i)
      map_add' := fun a b => funext fun i => map_add ((F i).rho g) (a i) (b i)
      map_smul' := fun c a => funext fun i => map_smul ((F i).rho g) c (a i) }
  change LinearMap.trace ℂ (∀ i : ι, (F i).space) fG =
    ∑ i : ι, LinearMap.trace ℂ (F i).space ((F i).rho g)
  have hdecomp : fG =
      ∑ i : ι,
        (LinearMap.single ℂ (fun j : ι => (F j).space) i).comp
          (((F i).rho g).comp (LinearMap.proj i)) := by
    apply LinearMap.ext
    intro f
    funext j
    simp only [LinearMap.sum_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.proj_apply, Finset.sum_apply]
    rw [Finset.sum_eq_single j]
    · simp; rfl
    · intro i _ hij
      rw [LinearMap.single_apply, Pi.single_eq_of_ne hij.symm]
    · intro h
      exact False.elim (h (Finset.mem_univ j))
  rw [hdecomp, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc]
  have hps : (LinearMap.proj i).comp (LinearMap.single ℂ (fun j : ι => (F j).space) i) =
      LinearMap.id := by
    ext v; simp
  rw [hps, LinearMap.comp_id]

/-- Dependent `ℂ`-linear equivalence along an index equality `a = b`. -/
private def depLinearCast {α : Type*} (F : α → Type*) [∀ a, AddCommGroup (F a)]
    [∀ a, Module ℂ (F a)] {a b : α} (h : a = b) : F a ≃ₗ[ℂ] F b :=
  h ▸ LinearEquiv.refl ℂ (F a)

private lemma depLinearCast_symm_self {α : Type*} (F : α → Type*) [∀ a, AddCommGroup (F a)]
    [∀ a, Module ℂ (F a)] {a b : α} (h : a = b) (x : F a) :
    depLinearCast F h.symm (depLinearCast F h x) = x := by
  cases h; rfl

private lemma depLinearCast_conj {α : Type*} (F : α → Type*) [∀ a, AddCommGroup (F a)]
    [∀ a, Module ℂ (F a)] (H : α → Type*) [∀ a, AddCommGroup (H a)] [∀ a, Module ℂ (H a)]
    (T : ∀ a, F a →ₗ[ℂ] H a) {a b : α} (h : a = b) (x : F a) (y : H a) (hy : y = T a x) :
    depLinearCast H h y = T b (depLinearCast F h x) := by
  cases h; exact hy

/-- Combining two finite `Fin`-indexed products of `ℂ`-modules along `Fin.addCases`. -/
private def finAddPiEquiv {α : Type*} (F : α → Type*) [∀ a, AddCommGroup (F a)]
    [∀ a, Module ℂ (F a)] {k₁ k₂ : ℕ} (S₁ : Fin k₁ → α) (S₂ : Fin k₂ → α) :
    ((∀ i : Fin k₁, F (S₁ i)) × (∀ j : Fin k₂, F (S₂ j))) ≃ₗ[ℂ]
      (∀ l : Fin (k₁ + k₂), F (Fin.addCases S₁ S₂ l)) :=
  let hl : ∀ i : Fin k₁, Fin.addCases S₁ S₂ (Fin.castAdd k₂ i) = S₁ i := Fin.addCases_left
  let hr : ∀ j : Fin k₂, Fin.addCases S₁ S₂ (Fin.natAdd k₁ j) = S₂ j := Fin.addCases_right
  { toFun := fun p => Fin.addCases (motive := fun l => F (Fin.addCases S₁ S₂ l))
      (fun i => depLinearCast F (hl i).symm (p.1 i))
      (fun j => depLinearCast F (hr j).symm (p.2 j))
    invFun := fun f =>
      (fun i => depLinearCast F (hl i) (f (Fin.castAdd k₂ i)),
       fun j => depLinearCast F (hr j) (f (Fin.natAdd k₁ j)))
    left_inv := fun p => Prod.ext
      (funext fun i => by
        change depLinearCast F (hl i)
            (Fin.addCases (motive := fun l => F (Fin.addCases S₁ S₂ l))
              (fun i' => depLinearCast F (hl i').symm (p.1 i'))
              (fun j' => depLinearCast F (hr j').symm (p.2 j')) (Fin.castAdd k₂ i)) = p.1 i
        rw [Fin.addCases_left (motive := fun l => F (Fin.addCases S₁ S₂ l))]
        exact depLinearCast_symm_self F (hl i).symm (p.1 i))
      (funext fun j => by
        change depLinearCast F (hr j)
            (Fin.addCases (motive := fun l => F (Fin.addCases S₁ S₂ l))
              (fun i' => depLinearCast F (hl i').symm (p.1 i'))
              (fun j' => depLinearCast F (hr j').symm (p.2 j')) (Fin.natAdd k₁ j)) = p.2 j
        rw [Fin.addCases_right (motive := fun l => F (Fin.addCases S₁ S₂ l))]
        exact depLinearCast_symm_self F (hr j).symm (p.2 j))
    right_inv := fun f => funext fun l =>
      Fin.addCases
        (fun i => by
          dsimp only; rw [Fin.addCases_left (motive := fun l => F (Fin.addCases S₁ S₂ l))]
          exact depLinearCast_symm_self F (hl i) _)
        (fun j => by
          dsimp only; rw [Fin.addCases_right (motive := fun l => F (Fin.addCases S₁ S₂ l))]
          exact depLinearCast_symm_self F (hr j) _) l
    map_add' := fun p q => funext fun l =>
      Fin.addCases
        (fun i => by simp only [Fin.addCases_left, Pi.add_apply, Prod.fst_add, map_add])
        (fun j => by simp only [Fin.addCases_right, Pi.add_apply, Prod.snd_add, map_add]) l
    map_smul' := fun c p => funext fun l =>
      Fin.addCases
        (fun i => by
          simp only [Fin.addCases_left, Pi.smul_apply, Prod.smul_fst, RingHom.id_apply, map_smul])
        (fun j => by
          simp only [Fin.addCases_right, Pi.smul_apply, Prod.smul_snd, RingHom.id_apply, map_smul])
        l }

/-- Complete reducibility: every finite-dimensional complex representation of a finite group is
isomorphic to a finite direct sum of irreducible representations. -/
private lemma exists_irred_decomp {G : Type*} [Group G] [Finite G] (V : ComplexRep G) :
    ∃ (k : ℕ) (S : Fin k → {W : ComplexRep G // W.IsIrreducible}),
      Nonempty (ComplexRepEquiv V (piRep fun i => (S i).1)) := by
  suffices h : ∀ n : ℕ, ∀ W : ComplexRep G, Module.finrank ℂ W.space = n →
      ∃ (k : ℕ) (S : Fin k → {U : ComplexRep G // U.IsIrreducible}),
        Nonempty (ComplexRepEquiv W (piRep fun i => (S i).1)) from
    h (Module.finrank ℂ V.space) V rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W hWn
    by_cases h0 : n = 0
    · subst h0
      have hsub : Subsingleton W.space := Module.finrank_zero_iff.mp hWn
      let S₀ : Fin 0 → {U : ComplexRep G // U.IsIrreducible} := fun i => Fin.elim0 i
      let eq0 : W.space ≃ₗ[ℂ] ∀ i : Fin 0, (S₀ i).1.space :=
        { toFun := fun _ i => Fin.elim0 i
          invFun := fun _ => 0
          left_inv := fun _ => hsub.elim _ _
          right_inv := fun _ => funext fun i => Fin.elim0 i
          map_add' := fun _ _ => funext fun i => Fin.elim0 i
          map_smul' := fun _ _ => funext fun i => Fin.elim0 i }
      exact ⟨0, S₀, ⟨{ toLinearEquiv := eq0, map_rho := fun _ _ => funext fun i => Fin.elim0 i }⟩⟩
    · have hpos : 0 < Module.finrank ℂ W.space := by omega
      have hnt : Nontrivial W.space := Module.nontrivial_of_finrank_pos hpos
      by_cases hirr : W.IsIrreducible
      · let S₁ : Fin 1 → {U : ComplexRep G // U.IsIrreducible} := fun _ => ⟨W, hirr⟩
        let eq1 : W.space ≃ₗ[ℂ] ∀ i : Fin 1, (S₁ i).1.space :=
          { toFun := fun w _ => w
            invFun := fun f => f 0
            left_inv := fun _ => rfl
            right_inv := fun f => funext fun i => by rw [Subsingleton.elim i 0]
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        exact ⟨1, S₁, ⟨{ toLinearEquiv := eq1, map_rho := fun _ _ => rfl }⟩⟩
      · have hex : ∃ U : Submodule ℂ W.space,
            (∀ (g : G), ∀ u ∈ U, W.rho g u ∈ U) ∧ U ≠ ⊥ ∧ U ≠ ⊤ := by
          by_contra hno
          apply hirr
          refine ⟨hnt, fun U hU => ?_⟩
          by_cases hb : U = ⊥
          · exact Or.inl hb
          · refine Or.inr ?_
            by_contra ht
            exact hno ⟨U, hU, hb, ht⟩
        rcases hex with ⟨U, hUinv, hUb, hUt⟩
        rcases exists_invariant_compl W U hUinv with ⟨U', hU'inv, hcompl⟩
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq U U'
        rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero, hWn] at hsum
        have hUpos : 0 < Module.finrank ℂ ↥U :=
          have : Nontrivial ↥U := Submodule.nontrivial_iff_ne_bot.mpr hUb
          Module.finrank_pos
        have hU'pos : 0 < Module.finrank ℂ ↥U' := by
          have hUlt : Module.finrank ℂ ↥U < n := by
            rw [← hWn]
            exact lt_of_le_of_ne (Submodule.finrank_le U) (mt Submodule.eq_top_of_finrank_eq hUt)
          omega
        rcases ih (Module.finrank ℂ ↥U) (by omega) (subRep W U hUinv) rfl with
          ⟨k₁, S₁, ⟨e₁⟩⟩
        rcases ih (Module.finrank ℂ ↥U') (by omega) (subRep W U' hU'inv) rfl with
          ⟨k₂, S₂, ⟨e₂⟩⟩
        let splitW : (↥U × ↥U') ≃ₗ[ℂ] W.space := Submodule.prodEquivOfIsCompl U U' hcompl
        let S : Fin (k₁ + k₂) → {U : ComplexRep G // U.IsIrreducible} := Fin.addCases S₁ S₂
        let joinPi := finAddPiEquiv (fun A : {U : ComplexRep G // U.IsIrreducible} => A.1.space)
          S₁ S₂
        let fullE : W.space ≃ₗ[ℂ] ∀ l : Fin (k₁ + k₂), (S l).1.space :=
          (splitW.symm.trans (LinearEquiv.prodCongr e₁.toLinearEquiv e₂.toLinearEquiv)).trans
            joinPi
        refine ⟨k₁ + k₂, S, ⟨{
          toLinearEquiv := fullE
          map_rho := fun g w => by
            obtain ⟨⟨u, u'⟩, rfl⟩ := splitW.surjective w
            have hgw : W.rho g (splitW (u, u')) =
                splitW (⟨W.rho g u.1, hUinv g u.1 u.2⟩, ⟨W.rho g u'.1, hU'inv g u'.1 u'.2⟩) :=
              map_add (W.rho g) u.1 u'.1
            funext l
            have hl : ∀ i : Fin k₁, S (Fin.castAdd k₂ i) = S₁ i := Fin.addCases_left
            have hr : ∀ j : Fin k₂, S (Fin.natAdd k₁ j) = S₂ j := Fin.addCases_right
            have hf1 : fullE (W.rho g (splitW (u, u'))) =
                joinPi (e₁.toLinearEquiv ⟨W.rho g u.1, hUinv g u.1 u.2⟩,
                  e₂.toLinearEquiv ⟨W.rho g u'.1, hU'inv g u'.1 u'.2⟩) := by
              change joinPi ((LinearEquiv.prodCongr e₁.toLinearEquiv e₂.toLinearEquiv)
                (splitW.symm (W.rho g (splitW (u, u'))))) = _
              rw [hgw, splitW.symm_apply_apply]; rfl
            have hf2 : fullE (splitW (u, u')) =
                joinPi (e₁.toLinearEquiv u, e₂.toLinearEquiv u') := by
              change joinPi ((LinearEquiv.prodCongr e₁.toLinearEquiv e₂.toLinearEquiv)
                (splitW.symm (splitW (u, u')))) = _
              rw [splitW.symm_apply_apply]; rfl
            change fullE (W.rho g (splitW (u, u'))) l = (S l).1.rho g (fullE (splitW (u, u')) l)
            rw [hf1, hf2]
            refine Fin.addCases (fun i => ?_) (fun j => ?_) l
            · dsimp only [joinPi, finAddPiEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
                AddHom.coe_mk]
              rw [Fin.addCases_left (motive := fun l => (S l).1.space),
                Fin.addCases_left (motive := fun l => (S l).1.space)]
              exact depLinearCast_conj
                (fun A : {U : ComplexRep G // U.IsIrreducible} => A.1.space)
                (fun A => A.1.space) (fun A => A.1.rho g) (hl i).symm _ _
                (congrFun (e₁.map_rho g u) i)
            · dsimp only [joinPi, finAddPiEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
                AddHom.coe_mk]
              rw [Fin.addCases_right (motive := fun l => (S l).1.space),
                Fin.addCases_right (motive := fun l => (S l).1.space)]
              exact depLinearCast_conj
                (fun A : {U : ComplexRep G // U.IsIrreducible} => A.1.space)
                (fun A => A.1.space) (fun A => A.1.rho g) (hr j).symm _ _
                (congrFun (e₂.map_rho g u') j) }⟩⟩

/-- Left regular representation `ℂ[G]` of a finite group `G` (realized on `Fin |G| → ℂ` so it
stays in `Type` for arbitrary universe `G : Type*`). -/
private noncomputable def leftRegRep (G : Type*) [Group G] [Fintype G] : ComplexRep G :=
  let eG : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
  { space := Fin (Fintype.card G) → ℂ
    instAddCommGroup := inferInstance
    instModule := inferInstance
    instFinite := inferInstance
    rho :=
      { toFun := fun g =>
          { toFun := fun f i => f (eG (g⁻¹ * eG.symm i))
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        map_one' := by ext f i; simp
        map_mul' := fun g h => by ext f i; simp [mul_assoc] } }

private lemma leftRegRep_character {G : Type*} [Group G] [Fintype G] [DecidableEq G] (g : G) :
    (leftRegRep G).character g = if g = 1 then (Fintype.card G : ℂ) else 0 := by
  let eG : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
  let b : Module.Basis (Fin (Fintype.card G)) ℂ (leftRegRep G).space :=
    Pi.basisFun ℂ (Fin (Fintype.card G))
  unfold ComplexRep.character
  rw [LinearMap.trace_eq_matrix_trace ℂ b]
  simp only [Matrix.trace, Matrix.diag]
  by_cases hg : g = 1
  · subst hg
    have h1 : ∀ i : Fin (Fintype.card G),
        LinearMap.toMatrix b b ((leftRegRep G).rho 1) i i = 1 := by
      intro i
      rw [LinearMap.toMatrix_apply]
      have hb : b i = Pi.single (M := fun _ => ℂ) i 1 := Pi.basisFun_apply ℂ _ i
      change (b i) (eG ((1 : G)⁻¹ * eG.symm i)) = 1
      rw [hb, inv_one, one_mul, eG.apply_symm_apply, Pi.single_eq_same]
    rw [if_pos rfl]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  · rw [if_neg hg]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [LinearMap.toMatrix_apply]
    have hb : b i = Pi.single (M := fun _ => ℂ) i 1 := Pi.basisFun_apply ℂ _ i
    change (b i) (eG (g⁻¹ * eG.symm i)) = 0
    rw [hb]
    refine Pi.single_eq_of_ne' ?_ _
    intro heq
    apply hg
    have hx : g⁻¹ * eG.symm i = eG.symm i := by
      have := congrArg eG.symm heq
      simpa using this
    exact inv_eq_one.mp (mul_right_cancel (hx.trans (one_mul _).symm))

/-- Multiplicity of any irreducible representation `ρ` in `ℂ[G]` equals `ρ.degree > 0`. -/
private lemma multiplicity_leftRegRep {G : Type*} [Group G] [Fintype G] (ρ : IrredRep G) :
    ρ.multiplicity (leftRegRep G) = ρ.degree ∧ 0 < ρ.degree := by
  classical
  refine Quotient.inductionOn ρ fun V => ?_
  have h1 := finrank_intertwinerSubmodule V.1 (leftRegRep G)
  simp_rw [leftRegRep_character] at h1
  rw [Finset.sum_eq_single (1 : G)] at h1
  · have hG0 : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [↓reduceIte, inv_one, ← mul_assoc, inv_mul_cancel₀ hG0, one_mul] at h1
    have htr1 : V.1.character 1 = (Module.finrank ℂ V.1.space : ℂ) := by
      unfold ComplexRep.character
      rw [V.1.rho.map_one]
      exact LinearMap.trace_id (R := ℂ) (M := V.1.space)
    rw [htr1] at h1
    have heq : Module.finrank ℂ ↥(intertwinerSubmodule V.1 (leftRegRep G)) =
        Module.finrank ℂ V.1.space := Nat.cast_injective h1
    have : Nontrivial V.1.space := V.2.1
    exact ⟨heq, Module.finrank_pos⟩
  · intro g _ hg
    simp [hg]
  · intro h
    exact False.elim (h (Finset.mem_univ 1))

/-- Every finite group has only finitely many isomorphism classes of irreducible finite-dimensional
complex representations. -/
theorem irredRep_finite (G : Type*) [Group G] [Finite G] : Finite (IrredRep G) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  rcases exists_irred_decomp (leftRegRep G) with ⟨k, S, ⟨e⟩⟩
  refine Finite.of_surjective (fun i : Fin k => Quotient.mk (irredRepSetoid G) (S i)) ?_
  intro ρ
  by_contra hno
  have hmul0 : (ρ.multiplicity (leftRegRep G) : ℂ) = 0 := by
    refine Quotient.inductionOn ρ (fun V hnoV => ?_) hno
    change (Module.finrank ℂ ↥(intertwinerSubmodule V.1 (leftRegRep G)) : ℂ) = 0
    rw [finrank_intertwinerSubmodule]
    have hchar : ∀ g : G, (leftRegRep G).character g =
        ∑ i : Fin k, (S i).1.character g := by
      intro g
      rw [← piRep_character (fun i => (S i).1) g]
      unfold ComplexRep.character
      rw [← LinearMap.trace_conj' ((leftRegRep G).rho g) e.toLinearEquiv]
      congr 1
      ext f
      exact (e.map_rho g (e.toLinearEquiv.symm f)).trans
        (congrArg ((piRep fun i => (S i).1).rho g) (e.toLinearEquiv.apply_symm_apply f))
    simp_rw [hchar, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    let qV : IrredRep G := Quotient.mk (irredRepSetoid G) V
    let qS : IrredRep G := Quotient.mk (irredRepSetoid G) (S i)
    have horth : (Fintype.card G : ℂ)⁻¹ * ∑ g : G, qS.character g * qV.character g⁻¹ =
        if qV = qS then 1 else 0 := irredRep_first_orthogonality qV qS
    have hne : qV ≠ qS := fun h => hnoV ⟨i, h.symm⟩
    rw [if_neg hne] at horth
    exact horth
  have hm := multiplicity_leftRegRep ρ
  have h0 : ρ.multiplicity (leftRegRep G) = 0 := Nat.cast_eq_zero.mp hmul0
  omega

noncomputable instance irredRepFintype (G : Type*) [Group G] [Finite G] :
    Fintype (IrredRep G) :=
  @Fintype.ofFinite (IrredRep G) (irredRep_finite G)

/-- Character expansion of any finite-dimensional complex representation in `Irr(G)`. -/
private lemma character_eq_sum_irred {G : Type*} [Group G] [Finite G] (W : ComplexRep G)
    (g : G) :
    W.character g = ∑ ρ : IrredRep G, (ρ.multiplicity W : ℂ) * ρ.character g := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  rcases exists_irred_decomp W with ⟨k, S, ⟨e⟩⟩
  have hchar : ∀ h : G, W.character h = ∑ i : Fin k, (S i).1.character h := by
    intro h
    rw [← piRep_character (fun i => (S i).1) h]
    unfold ComplexRep.character
    rw [← LinearMap.trace_conj' (W.rho h) e.toLinearEquiv]
    congr 1
    ext f
    exact (e.map_rho h (e.toLinearEquiv.symm f)).trans
      (congrArg ((piRep fun i => (S i).1).rho h) (e.toLinearEquiv.apply_symm_apply f))
  have hmult : ∀ ρ : IrredRep G, (ρ.multiplicity W : ℂ) =
      ((Finset.univ.filter fun i : Fin k =>
        Quotient.mk (irredRepSetoid G) (S i) = ρ).card : ℂ) := by
    intro ρ
    have hm : (ρ.multiplicity W : ℂ) =
        (Fintype.card G : ℂ)⁻¹ * ∑ h : G, W.character h * ρ.character h⁻¹ :=
      Quotient.inductionOn ρ fun V => finrank_intertwinerSubmodule V.1 W
    rw [hm]
    simp_rw [hchar, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    have hterm : ∀ i : Fin k,
        (Fintype.card G : ℂ)⁻¹ * ∑ h : G, (S i).1.character h * ρ.character h⁻¹ =
          if ρ = Quotient.mk (irredRepSetoid G) (S i) then 1 else 0 := fun i =>
      irredRep_first_orthogonality ρ (Quotient.mk (irredRepSetoid G) (S i))
    simp_rw [hterm]
    have hboole : (∑ i : Fin k,
        (if ρ = Quotient.mk (irredRepSetoid G) (S i) then (1 : ℂ) else 0)) =
        ((Finset.univ.filter fun i : Fin k =>
          Quotient.mk (irredRepSetoid G) (S i) = ρ).card : ℂ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2
      refine Finset.filter_congr fun i _ => eq_comm
    exact hboole
  rw [hchar]
  simp_rw [hmult]
  symm
  calc
    ∑ ρ : IrredRep G,
        ((Finset.univ.filter fun i : Fin k =>
          Quotient.mk (irredRepSetoid G) (S i) = ρ).card : ℂ) * ρ.character g
      = ∑ ρ : IrredRep G,
          ∑ i ∈ Finset.univ.filter (fun i : Fin k =>
            Quotient.mk (irredRepSetoid G) (S i) = ρ), (S i).1.character g := by
          refine Finset.sum_congr rfl fun ρ _ => ?_
          have hsub : ∀ i ∈ Finset.univ.filter (fun i : Fin k =>
              Quotient.mk (irredRepSetoid G) (S i) = ρ),
              (S i).1.character g = ρ.character g := by
            intro i hi
            rw [← (Finset.mem_filter.mp hi).2]
            rfl
          rw [Finset.sum_congr rfl hsub, Finset.sum_const, nsmul_eq_mul]
      _ = ∑ i : Fin k, (S i).1.character g :=
        Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _

private lemma finrank_eq_sum_irred {G : Type*} [Group G] [Finite G] (W : ComplexRep G) :
    Module.finrank ℂ W.space = ∑ ρ : IrredRep G, ρ.multiplicity W * ρ.degree := by
  have h := character_eq_sum_irred W 1
  have hW1 : W.character 1 = (Module.finrank ℂ W.space : ℂ) := by
    unfold ComplexRep.character
    rw [W.rho.map_one]
    exact LinearMap.trace_id (R := ℂ) (M := W.space)
  have hρ1 : ∀ ρ : IrredRep G, ρ.character 1 = (ρ.degree : ℂ) := fun ρ =>
    Quotient.inductionOn ρ fun V => by
      change LinearMap.trace ℂ V.1.space (V.1.rho 1) = (Module.finrank ℂ V.1.space : ℂ)
      rw [V.1.rho.map_one]
      exact LinearMap.trace_id (R := ℂ) (M := V.1.space)
  rw [hW1] at h
  simp_rw [hρ1] at h
  exact_mod_cast h

/-- Schur's second orthogonality relation for irreducible characters of a finite group `G`:
`∑_{ρ ∈ Irr(G)} χ_ρ(a) χ_ρ(b⁻¹) = #{u ∈ G : u a u⁻¹ = b}`. -/
theorem irredRep_second_orthogonality {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (a b : G) :
    ∑ ρ : IrredRep G, ρ.character a * ρ.character b⁻¹ =
      ((Finset.univ.filter fun u : G => u * a * u⁻¹ = b).card : ℂ) := by
  have hG0 : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  -- Central sum acts on each irreducible `V` as `(|G| χ_V(a) / dim V) • id`.
  have hcent : ∀ ρ : IrredRep G,
      ∑ u : G, ρ.character (u * a * u⁻¹ * b⁻¹) =
        (Fintype.card G : ℂ) * (ρ.character a * ρ.character b⁻¹) / (ρ.degree : ℂ) := by
    intro ρ
    refine Quotient.inductionOn ρ fun V => ?_
    let C : V.1.space →ₗ[ℂ] V.1.space := ∑ u : G, V.1.rho (u * a * u⁻¹)
    have hCint : C ∈ intertwinerSubmodule V.1 V.1 := by
      intro g
      ext v
      simp only [C, LinearMap.coe_comp, Function.comp_apply, LinearMap.sum_apply, map_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ fun u => ?_
      change V.1.rho (u * a * u⁻¹) (V.1.rho g v) =
        V.1.rho g (V.1.rho (g⁻¹ * u * a * (g⁻¹ * u)⁻¹) v)
      rw [← Module.End.mul_apply, ← V.1.rho.map_mul, ← Module.End.mul_apply, ← V.1.rho.map_mul]
      have hgrp : u * a * u⁻¹ * g = g * (g⁻¹ * u * a * (g⁻¹ * u)⁻¹) := by group
      rw [hgrp]
    rcases schur_scalar V.2 C hCint with ⟨c, hc⟩
    have htrC : LinearMap.trace ℂ V.1.space C = (Fintype.card G : ℂ) * V.1.character a := by
      simp only [C, map_sum]
      have hconj : ∀ u : G, LinearMap.trace ℂ V.1.space (V.1.rho (u * a * u⁻¹)) =
          V.1.character a := by
        intro u
        rw [V.1.rho.map_mul, V.1.rho.map_mul]
        change LinearMap.trace ℂ V.1.space
            (((V.1.rho u).comp (V.1.rho a)).comp (V.1.rho u⁻¹)) = _
        rw [LinearMap.trace_comp_comm', ← LinearMap.comp_assoc]
        have h1 : (V.1.rho u⁻¹).comp (V.1.rho u) = LinearMap.id := by
          change V.1.rho u⁻¹ * V.1.rho u = 1
          rw [← V.1.rho.map_mul, inv_mul_cancel, V.1.rho.map_one]
        rw [h1, LinearMap.id_comp]
        rfl
      simp_rw [hconj, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have htrC2 : LinearMap.trace ℂ V.1.space C = c * (Module.finrank ℂ V.1.space : ℂ) := by
      rw [hc, map_smul, LinearMap.trace_id, smul_eq_mul]
    have : Nontrivial V.1.space := V.2.1
    have hd0 : (Module.finrank ℂ V.1.space : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
    have hc_eq : c = (Fintype.card G : ℂ) * V.1.character a /
        (Module.finrank ℂ V.1.space : ℂ) :=
      (eq_div_iff hd0).mpr (htrC2.symm.trans htrC)
    have hsum : (∑ u : G, LinearMap.trace ℂ V.1.space (V.1.rho (u * a * u⁻¹ * b⁻¹))) =
        LinearMap.trace ℂ V.1.space (C.comp (V.1.rho b⁻¹)) := by
      have hcb : C.comp (V.1.rho b⁻¹) = ∑ u : G, V.1.rho (u * a * u⁻¹ * b⁻¹) := by
        ext v
        simp only [C, LinearMap.coe_comp, Function.comp_apply, LinearMap.sum_apply,
          V.1.rho.map_mul, Module.End.mul_apply]
      rw [hcb, map_sum]
    change (∑ u : G, LinearMap.trace ℂ V.1.space (V.1.rho (u * a * u⁻¹ * b⁻¹))) =
      (Fintype.card G : ℂ) * (V.1.character a * V.1.character b⁻¹) /
        (Module.finrank ℂ V.1.space : ℂ)
    rw [hsum, hc, LinearMap.smul_comp, LinearMap.id_comp, map_smul, smul_eq_mul, hc_eq]
    change (Fintype.card G : ℂ) * V.1.character a / (Module.finrank ℂ V.1.space : ℂ) *
        V.1.character b⁻¹ = _
    rw [div_mul_eq_mul_div, mul_assoc]
  -- Sum against the regular character.
  have hlhs : ∑ u : G, (leftRegRep G).character (u * a * u⁻¹ * b⁻¹) =
      (Fintype.card G : ℂ) *
        ((Finset.univ.filter fun u : G => u * a * u⁻¹ = b).card : ℂ) := by
    simp_rw [leftRegRep_character, mul_inv_eq_one]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hrhs : ∑ u : G, (leftRegRep G).character (u * a * u⁻¹ * b⁻¹) =
      (Fintype.card G : ℂ) * ∑ ρ : IrredRep G, ρ.character a * ρ.character b⁻¹ := by
    simp_rw [character_eq_sum_irred (leftRegRep G)]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hcent, (multiplicity_leftRegRep _).1]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    have hd0 : (ρ.degree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (multiplicity_leftRegRep ρ).2.ne'
    rw [mul_div_cancel₀ _ hd0]
  exact mul_left_cancel₀ hG0 (hrhs.symm.trans hlhs)

/-- Number of irreducible complex representations of a finite group `G` equals the number of
commuting pairs divided by `|G|`. -/
private lemma card_irredRep_mul_card (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    Fintype.card (IrredRep G) * Fintype.card G =
      (Finset.univ.filter fun p : G × G => p.1 * p.2 = p.2 * p.1).card := by
  have hG0 : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : ∑ a : G, ∑ ρ : IrredRep G, ρ.character a * ρ.character a⁻¹ =
      (Fintype.card (IrredRep G) : ℂ) * (Fintype.card G : ℂ) := by
    classical
    rw [Finset.sum_comm]
    have hterm : ∀ ρ : IrredRep G,
        ∑ a : G, ρ.character a * ρ.character a⁻¹ = (Fintype.card G : ℂ) := by
      intro ρ
      have ho := irredRep_first_orthogonality ρ ρ
      rw [if_pos rfl] at ho
      exact ((inv_mul_eq_one₀ hG0).mp ho).symm
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp_rw [irredRep_second_orthogonality] at hsum
  have hcomm : (∑ a : G, ((Finset.univ.filter fun u : G => u * a * u⁻¹ = a).card : ℂ)) =
      ((Finset.univ.filter fun p : G × G => p.1 * p.2 = p.2 * p.1).card : ℂ) := by
    norm_cast
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hiff : (u * a * u⁻¹ = a) ↔ (a * u = u * a) := by
      rw [mul_inv_eq_iff_eq_mul, eq_comm]
    by_cases h : a * u = u * a <;> simp [hiff, h]
  rw [hcomm] at hsum
  exact_mod_cast hsum.symm

/-- The `ℂ`-subalgebra `End_G(U)` of `G`-equivariant linear endomorphisms of `U`. -/
def centralizerEndSubalgebra {G : Type*} [Group G] (U : ComplexRep G) :
    Subalgebra ℂ (Module.End ℂ U.space) where
  carrier := (intertwinerSubmodule U U : Set (U.space →ₗ[ℂ] U.space))
  zero_mem' := (intertwinerSubmodule U U).zero_mem
  add_mem' h₁ h₂ := (intertwinerSubmodule U U).add_mem h₁ h₂
  one_mem' g := (LinearMap.id_comp (U.rho g)).trans (LinearMap.comp_id (U.rho g)).symm
  mul_mem' {f₁ f₂} h₁ h₂ g :=
    (LinearMap.comp_assoc (U.rho g) f₂ f₁).trans
      ((congrArg (f₁.comp ·) (h₂ g)).trans
        ((LinearMap.comp_assoc f₂ (U.rho g) f₁).symm.trans
          ((congrArg (·.comp f₂) (h₁ g)).trans (LinearMap.comp_assoc f₂ f₁ (U.rho g)))))
  algebraMap_mem' c g :=
    (LinearMap.smul_comp c LinearMap.id (U.rho g)).trans
      ((congrArg (c • ·) ((LinearMap.id_comp (U.rho g)).trans
        (LinearMap.comp_id (U.rho g)).symm)).trans
          (LinearMap.comp_smul (U.rho g) c LinearMap.id).symm)

/-- Post-composition algebra homomorphism `End_G(U) →ₐ[ℂ] End_ℂ(Hom_G(W, U))`. -/
def postCompEndAlgHom {G : Type*} [Group G] (W U : ComplexRep G) :
    ↥(centralizerEndSubalgebra U) →ₐ[ℂ] Module.End ℂ ↥(intertwinerSubmodule W U) where
  toFun T :=
    { toFun := fun f =>
        ⟨T.1.comp f.1, fun g =>
          (LinearMap.comp_assoc (W.rho g) f.1 T.1).trans
            ((congrArg (T.1.comp ·) (f.2 g)).trans
              ((LinearMap.comp_assoc f.1 (U.rho g) T.1).symm.trans
                ((congrArg (·.comp f.1) (T.2 g)).trans
                  (LinearMap.comp_assoc f.1 T.1 (U.rho g)))))⟩
      map_add' := fun f₁ f₂ => Subtype.ext (LinearMap.comp_add f₁.1 f₂.1 T.1)
      map_smul' := fun c f => Subtype.ext (LinearMap.comp_smul T.1 c f.1) }
  map_one' := LinearMap.ext fun _ => Subtype.ext rfl
  map_mul' _ _ := LinearMap.ext fun _ => Subtype.ext rfl
  map_zero' := LinearMap.ext fun _ => Subtype.ext rfl
  map_add' _ _ := LinearMap.ext fun _ => Subtype.ext rfl
  commutes' _ := LinearMap.ext fun _ => Subtype.ext rfl

/-- Isotypic Wedderburn decomposition of `End_G(U)` and exact Fourier trace formula on each
multiplicity space `Hom_G(ρ, U)`. -/
private lemma isotypic_end_equiv_and_trace {G : Type*} [Group G] [Fintype G] (U : ComplexRep G) :
    Function.Bijective
      (fun T : ↥(centralizerEndSubalgebra U) =>
        fun ρ : IrredRep G => postCompEndAlgHom ρ.rep U T) ∧
    ∀ (T : ↥(centralizerEndSubalgebra U)) (ρ : IrredRep G),
      LinearMap.trace ℂ ↥(intertwinerSubmodule ρ.rep U) (postCompEndAlgHom ρ.rep U T) =
        (Fintype.card G : ℂ)⁻¹ *
          ∑ k : G, ρ.character k⁻¹ * LinearMap.trace ℂ U.space (T.1.comp (U.rho k)) := by
  classical
  have hrep_irr : ∀ ρ : IrredRep G, ρ.rep.IsIrreducible := fun ρ => (Quotient.out ρ).2
  have hrep_mk : ∀ ρ : IrredRep G,
      Quotient.mk (irredRepSetoid G) ⟨ρ.rep, hrep_irr ρ⟩ = ρ := fun ρ => Quotient.out_eq ρ
  -- Build the isotypic evaluation map `ev : (∀ ρ, Hom_G(ρ.rep, U) ⊗ ρ.rep) →ₗ[ℂ] U`.
  let ev : (∀ ρ : IrredRep G, ↥(intertwinerSubmodule ρ.rep U) ⊗[ℂ] ρ.rep.space) →ₗ[ℂ] U.space :=
    { toFun := fun x => ∑ ρ : IrredRep G,
        TensorProduct.lift
          { toFun := fun f : ↥(intertwinerSubmodule ρ.rep U) => f.1
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl } (x ρ)
      map_add' := fun x y => by
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply] }
  have hev_eq : ∀ (g : G)
      (x : ∀ ρ : IrredRep G, ↥(intertwinerSubmodule ρ.rep U) ⊗[ℂ] ρ.rep.space),
      ev (fun ρ => TensorProduct.map LinearMap.id (ρ.rep.rho g) (x ρ)) = U.rho g (ev x) := by
    intro g x
    simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    refine TensorProduct.inductionOn (x ρ) (fun f w => ?_) (fun a b ha hb => by
      simp [map_add, ha, hb])
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lift.tmul,
      LinearMap.coe_mk, AddHom.coe_mk]
    exact LinearMap.congr_fun (f.2 g) w
  have hev_surj : Function.Surjective ev := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    have hran_inv : ∀ (g : G), ∀ u ∈ LinearMap.range ev, U.rho g u ∈ LinearMap.range ev := by
      rintro g _ ⟨x, rfl⟩
      exact ⟨fun ρ => TensorProduct.map LinearMap.id (ρ.rep.rho g) (x ρ), hev_eq g x⟩
    rcases exists_invariant_compl U (LinearMap.range ev) hran_inv with ⟨C, hCinv, hcompl⟩
    have hCne : C ≠ ⊥ := by
      intro hC0
      apply hne
      have hs := hcompl.sup_eq_top
      rw [hC0, sup_bot_eq] at hs
      exact hs
    rcases exists_irred_decomp (subRep U C hCinv) with ⟨k, S, ⟨eC⟩⟩
    have hk : 0 < k := by
      by_contra hk0
      have hk0' : k = 0 := by omega
      subst hk0'
      have hnt : Nontrivial ↥C := Submodule.nontrivial_iff_ne_bot.mpr hCne
      rcases exists_ne (0 : ↥C) with ⟨c, hc⟩
      have : (eC.toLinearEquiv c : ∀ i : Fin 0, (S i).1.space) = 0 :=
        funext fun i => Fin.elim0 i
      exact hc (eC.toLinearEquiv.injective (this.trans (map_zero _).symm))
    let i₀ : Fin k := ⟨0, hk⟩
    let ρ₀ : IrredRep G := Quotient.mk (irredRepSetoid G) (S i₀)
    have hiso : Nonempty (ComplexRepEquiv ρ₀.rep (S i₀).1) :=
      Quotient.exact (hrep_mk ρ₀)
    rcases hiso with ⟨e₀⟩
    let singS : (S i₀).1.space →ₗ[ℂ] ∀ j : Fin k, (S j).1.space :=
      LinearMap.single ℂ (fun j : Fin k => (S j).1.space) i₀
    let embS : (S i₀).1.space →ₗ[ℂ] ↥C :=
      (eC.toLinearEquiv.symm : (∀ j : Fin k, (S j).1.space) ≃ₗ[ℂ] ↥C).toLinearMap.comp singS
    let f₀ : ρ₀.rep.space →ₗ[ℂ] U.space :=
      C.subtype.comp (embS.comp e₀.toLinearEquiv.toLinearMap)
    have hf₀_mem : f₀ ∈ intertwinerSubmodule ρ₀.rep U := by
      intro g
      ext w
      change (embS (e₀.toLinearEquiv (ρ₀.rep.rho g w))).1 =
        U.rho g (embS (e₀.toLinearEquiv w)).1
      rw [e₀.map_rho g w]
      have hcg := eC.symm.map_rho g (singS (e₀.toLinearEquiv w))
      have hpi : (piRep fun l => (S l).1).rho g (singS (e₀.toLinearEquiv w)) =
          singS ((S i₀).1.rho g (e₀.toLinearEquiv w)) := by
        funext j
        change (S j).1.rho g
            ((Pi.single i₀ (e₀.toLinearEquiv w) : ∀ l, (S l).1.space) j) =
          (Pi.single i₀ ((S i₀).1.rho g (e₀.toLinearEquiv w)) : ∀ l, (S l).1.space) j
        by_cases h : j = i₀
        · subst h; simp
        · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero]
      change (eC.symm.toLinearEquiv (singS ((S i₀).1.rho g (e₀.toLinearEquiv w)))).1 = _
      rw [← hpi, hcg]
      rfl
    have : Nontrivial ρ₀.rep.space := (hrep_irr ρ₀).1
    rcases exists_ne (0 : ρ₀.rep.space) with ⟨w₀, hw₀⟩
    have hfwC : f₀ w₀ ∈ C := (embS (e₀.toLinearEquiv w₀)).2
    have hfwR : f₀ w₀ ∈ LinearMap.range ev := by
      refine ⟨Pi.single ρ₀ (⟨f₀, hf₀_mem⟩ ⊗ₜ[ℂ] w₀), ?_⟩
      simp only [ev, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single ρ₀]
      · simp
      · intro ρ _ hρ
        rw [Pi.single_eq_of_ne hρ, map_zero]
      · intro h
        exact False.elim (h (Finset.mem_univ ρ₀))
    have hfw0 : f₀ w₀ = 0 :=
      (Submodule.mem_bot ℂ).mp (hcompl.inf_eq_bot ▸ ⟨hfwR, hfwC⟩)
    have hemb0 : embS (e₀.toLinearEquiv w₀) = 0 := Subtype.ext hfw0
    have hpi0 := eC.toLinearEquiv.symm.injective (hemb0.trans (map_zero _).symm)
    have hs0 : e₀.toLinearEquiv w₀ = 0 := by
      have : Pi.single (M := fun j : Fin k => (S j).1.space) i₀ (e₀.toLinearEquiv w₀) i₀ = 0 :=
        congrFun hpi0 i₀
      simpa using this
    exact hw₀ (e₀.toLinearEquiv.injective (hs0.trans (map_zero _).symm))
  have hdim : Module.finrank ℂ
      (∀ ρ : IrredRep G, ↥(intertwinerSubmodule ρ.rep U) ⊗[ℂ] ρ.rep.space) =
      Module.finrank ℂ U.space := by
    rw [Module.finrank_pi_fintype, finrank_eq_sum_irred U]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Module.finrank_tensorProduct]
    have hm : Module.finrank ℂ ↥(intertwinerSubmodule ρ.rep U) = ρ.multiplicity U := by
      conv_rhs => rw [← hrep_mk ρ]
      rfl
    have hd : Module.finrank ℂ ρ.rep.space = ρ.degree := by
      conv_rhs => rw [← hrep_mk ρ]
      rfl
    rw [hm, hd]
  have hev_inj : Function.Injective ev := by
    rw [← LinearMap.ker_eq_bot]
    have hrk := LinearMap.finrank_range_add_finrank_ker ev
    rw [LinearMap.range_eq_top.mpr hev_surj, finrank_top, hdim] at hrk
    exact Submodule.finrank_eq_zero.mp (Nat.add_left_cancel (hrk.trans (add_zero _).symm))
  let evEquiv : (∀ ρ : IrredRep G, ↥(intertwinerSubmodule ρ.rep U) ⊗[ℂ] ρ.rep.space) ≃ₗ[ℂ]
      U.space :=
    LinearEquiv.ofBijective ev ⟨hev_inj, hev_surj⟩
  -- Define the algebra map `Ψ : End_G(U) →ₗ[ℂ] ∀ ρ, End_ℂ(Hom_G(ρ.rep, U))`.
  let Ψ : ↥(centralizerEndSubalgebra U) →ₗ[ℂ]
      (∀ ρ : IrredRep G, Module.End ℂ ↥(intertwinerSubmodule ρ.rep U)) :=
    { toFun := fun T ρ => postCompEndAlgHom ρ.rep U T
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinter : ∀ (T : ↥(centralizerEndSubalgebra U)) (k : G)
      (x : ∀ ρ : IrredRep G, ↥(intertwinerSubmodule ρ.rep U) ⊗[ℂ] ρ.rep.space),
      (T.1.comp (U.rho k)) (evEquiv x) =
        evEquiv (fun ρ => TensorProduct.map (Ψ T ρ) (ρ.rep.rho k) (x ρ)) := by
    intro T k x
    change T.1 (U.rho k (ev x)) =
      ev (fun ρ => TensorProduct.map (Ψ T ρ) (ρ.rep.rho k) (x ρ))
    rw [← hev_eq k x]
    simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    refine TensorProduct.inductionOn (x ρ) (fun f w => ?_) (fun a b ha hb => by
      simp [map_add, ha, hb])
    rfl
  have hΨ_inj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro T hT
    apply Subtype.ext
    ext u
    obtain ⟨x, rfl⟩ := evEquiv.surjective u
    have h1 := hinter T 1 x
    have hT0 : Ψ T = 0 := LinearMap.mem_ker.mp hT
    have h0 : (fun ρ : IrredRep G =>
        TensorProduct.map (Ψ T ρ) (ρ.rep.rho 1) (x ρ)) = 0 := by
      funext ρ
      rw [hT0, Pi.zero_apply]
      have hz : TensorProduct.map
          (0 : ↥(intertwinerSubmodule ρ.rep U) →ₗ[ℂ] ↥(intertwinerSubmodule ρ.rep U))
          (ρ.rep.rho 1) = 0 := by ext; simp
      rw [hz, LinearMap.zero_apply]; rfl
    have hl : (T.1.comp (U.rho 1)) (evEquiv x) = T.1 (evEquiv x) := by
      rw [U.rho.map_one]; rfl
    rw [hl, h0, map_zero] at h1
    exact h1
  have hdimEnd : Module.finrank ℂ ↥(centralizerEndSubalgebra U) =
      Module.finrank ℂ (∀ ρ : IrredRep G, Module.End ℂ ↥(intertwinerSubmodule ρ.rep U)) := by
    have hlhs : (Module.finrank ℂ ↥(intertwinerSubmodule U U) : ℂ) =
        (Fintype.card G : ℂ)⁻¹ * ∑ g : G, U.character g * U.character g⁻¹ :=
      finrank_intertwinerSubmodule U U
    have hstep : (Fintype.card G : ℂ)⁻¹ * ∑ g : G, U.character g * U.character g⁻¹ =
        ∑ ρ₁ : IrredRep G, ((ρ₁.multiplicity U : ℂ) * (ρ₁.multiplicity U : ℂ)) := by
      calc
        (Fintype.card G : ℂ)⁻¹ * ∑ g : G, U.character g * U.character g⁻¹
          = (Fintype.card G : ℂ)⁻¹ * ∑ g : G, ∑ ρ₁ : IrredRep G,
              (ρ₁.multiplicity U : ℂ) * ρ₁.character g * U.character g⁻¹ := by
              congr 1; refine Finset.sum_congr rfl fun g _ => ?_
              rw [character_eq_sum_irred U g, Finset.sum_mul]
        _ = ∑ ρ₁ : IrredRep G, (Fintype.card G : ℂ)⁻¹ *
              ∑ g : G, ∑ ρ₂ : IrredRep G,
                (ρ₁.multiplicity U : ℂ) * ρ₁.character g *
                  ((ρ₂.multiplicity U : ℂ) * ρ₂.character g⁻¹) := by
              rw [Finset.sum_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl fun ρ₁ _ => ?_
              congr 1; refine Finset.sum_congr rfl fun g _ => ?_
              rw [character_eq_sum_irred U g⁻¹, Finset.mul_sum]
        _ = ∑ ρ₁ : IrredRep G, ((ρ₁.multiplicity U : ℂ) * (ρ₁.multiplicity U : ℂ)) := by
              refine Finset.sum_congr rfl fun ρ₁ _ => ?_
              rw [Finset.sum_comm, Finset.mul_sum]
              have hinner : ∀ ρ₂ : IrredRep G,
                  (Fintype.card G : ℂ)⁻¹ *
                    ∑ g : G, (ρ₁.multiplicity U : ℂ) * ρ₁.character g *
                      ((ρ₂.multiplicity U : ℂ) * ρ₂.character g⁻¹) =
                  (ρ₁.multiplicity U : ℂ) * (ρ₂.multiplicity U : ℂ) *
                    ((Fintype.card G : ℂ)⁻¹ * ∑ g : G, ρ₁.character g * ρ₂.character g⁻¹) := by
                intro ρ₂
                have hr : ∀ g : G,
                    (ρ₁.multiplicity U : ℂ) * ρ₁.character g *
                      ((ρ₂.multiplicity U : ℂ) * ρ₂.character g⁻¹) =
                    (ρ₁.multiplicity U : ℂ) * (ρ₂.multiplicity U : ℂ) *
                      (ρ₁.character g * ρ₂.character g⁻¹) := fun _ => by ring
                simp_rw [hr, ← Finset.mul_sum]
                ring
              simp_rw [hinner, irredRep_first_orthogonality]
              rw [Finset.sum_eq_single ρ₁]
              · simp
              · intro ρ₂ _ hne; simp [hne]
              · intro h; exact False.elim (h (Finset.mem_univ ρ₁))
    rw [hstep] at hlhs
    have hlhs_nat : Module.finrank ℂ ↥(centralizerEndSubalgebra U) =
        ∑ ρ : IrredRep G, ρ.multiplicity U * ρ.multiplicity U := by
      exact_mod_cast hlhs
    rw [hlhs_nat, Module.finrank_pi_fintype]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Module.finrank_linearMap]
    have hm : Module.finrank ℂ ↥(intertwinerSubmodule ρ.rep U) = ρ.multiplicity U := by
      conv_rhs => rw [← hrep_mk ρ]
      rfl
    rw [hm]
  have hΨ_bij : Function.Bijective Ψ :=
    ⟨hΨ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdimEnd).mp hΨ_inj⟩
  refine ⟨hΨ_bij, fun T ρ₀ => ?_⟩
  -- Compute `trace(T ∘ U.rho k)` via `evEquiv`.
  have htr_k : ∀ k : G,
      LinearMap.trace ℂ U.space (T.1.comp (U.rho k)) =
        ∑ ρ : IrredRep G,
          LinearMap.trace ℂ ↥(intertwinerSubmodule ρ.rep U) (Ψ T ρ) * ρ.character k := by
    intro k
    let D : (∀ ρ : IrredRep G, ↥(intertwinerSubmodule ρ.rep U) ⊗[ℂ] ρ.rep.space) →ₗ[ℂ]
        (∀ ρ : IrredRep G, ↥(intertwinerSubmodule ρ.rep U) ⊗[ℂ] ρ.rep.space) :=
      { toFun := fun x ρ => TensorProduct.map (Ψ T ρ) (ρ.rep.rho k) (x ρ)
        map_add' := fun x y => by funext ρ; simp [map_add]
        map_smul' := fun c x => by funext ρ; simp [map_smul] }
    have hconj : evEquiv.symm.toLinearMap.comp ((T.1.comp (U.rho k)).comp evEquiv.toLinearMap) =
        D := by
      apply LinearMap.ext
      intro x
      apply evEquiv.injective
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
        evEquiv.apply_symm_apply]
      exact hinter T k x
    rw [← LinearMap.trace_conj' (T.1.comp (U.rho k)) evEquiv.symm, LinearEquiv.conj_apply,
      LinearEquiv.symm_symm, LinearMap.comp_assoc, hconj]
    have hpi_tr : LinearMap.trace ℂ
        (∀ ρ : IrredRep G, ↥(intertwinerSubmodule ρ.rep U) ⊗[ℂ] ρ.rep.space) D =
        ∑ ρ : IrredRep G,
          LinearMap.trace ℂ (↥(intertwinerSubmodule ρ.rep U) ⊗[ℂ] ρ.rep.space)
            (TensorProduct.map (Ψ T ρ) (ρ.rep.rho k)) := by
      have hd_decomp : D = ∑ ρ : IrredRep G,
          (LinearMap.single ℂ
            (fun σ : IrredRep G => ↥(intertwinerSubmodule σ.rep U) ⊗[ℂ] σ.rep.space) ρ).comp
            ((TensorProduct.map (Ψ T ρ) (ρ.rep.rho k)).comp
              (LinearMap.proj ρ)) := by
        apply LinearMap.ext
        intro x
        funext σ
        simp only [D, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply,
          LinearMap.coe_comp, Function.comp_apply, LinearMap.proj_apply, Finset.sum_apply]
        rw [Finset.sum_eq_single σ]
        · simp
        · intro ρ _ hρ
          rw [LinearMap.single_apply, Pi.single_eq_of_ne hρ.symm]
        · intro h
          exact False.elim (h (Finset.mem_univ σ))
      rw [hd_decomp, map_sum]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc]
      have hps : (LinearMap.proj ρ).comp
          (LinearMap.single ℂ
            (fun σ : IrredRep G => ↥(intertwinerSubmodule σ.rep U) ⊗[ℂ] σ.rep.space) ρ) =
          LinearMap.id := by
        ext z
        simp
      rw [hps, LinearMap.comp_id]
    rw [hpi_tr]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [LinearMap.trace_tensorProduct']
    have hch : LinearMap.trace ℂ ρ.rep.space (ρ.rep.rho k) = ρ.character k := by
      conv_rhs => rw [← hrep_mk ρ]
      rfl
    rw [hch]
  have hrhs_eq : (Fintype.card G : ℂ)⁻¹ *
      (∑ k : G, ρ₀.character k⁻¹ * LinearMap.trace ℂ U.space (T.1.comp (U.rho k))) =
      ∑ ρ : IrredRep G, (Fintype.card G : ℂ)⁻¹ *
        ∑ k : G, ρ₀.character k⁻¹ *
          (LinearMap.trace ℂ ↥(intertwinerSubmodule ρ.rep U) (Ψ T ρ) * ρ.character k) := by
    calc
      (Fintype.card G : ℂ)⁻¹ *
          (∑ k : G, ρ₀.character k⁻¹ * LinearMap.trace ℂ U.space (T.1.comp (U.rho k)))
        = (Fintype.card G : ℂ)⁻¹ * ∑ k : G, ∑ ρ : IrredRep G,
            ρ₀.character k⁻¹ *
              (LinearMap.trace ℂ ↥(intertwinerSubmodule ρ.rep U) (Ψ T ρ) * ρ.character k) := by
            congr 1; refine Finset.sum_congr rfl fun k _ => ?_
            rw [htr_k k, Finset.mul_sum]
      _ = _ := by rw [Finset.sum_comm, Finset.mul_sum]
  rw [hrhs_eq]
  have hterm : ∀ ρ : IrredRep G,
      (Fintype.card G : ℂ)⁻¹ *
        ∑ k : G, ρ₀.character k⁻¹ *
          (LinearMap.trace ℂ ↥(intertwinerSubmodule ρ.rep U) (Ψ T ρ) * ρ.character k) =
      LinearMap.trace ℂ ↥(intertwinerSubmodule ρ.rep U) (Ψ T ρ) *
        ((Fintype.card G : ℂ)⁻¹ * ∑ k : G, ρ.character k * ρ₀.character k⁻¹) := by
    intro ρ
    have hr : ∀ k : G,
        ρ₀.character k⁻¹ *
          (LinearMap.trace ℂ ↥(intertwinerSubmodule ρ.rep U) (Ψ T ρ) * ρ.character k) =
        LinearMap.trace ℂ ↥(intertwinerSubmodule ρ.rep U) (Ψ T ρ) *
          (ρ.character k * ρ₀.character k⁻¹) := fun _ => by ring
    simp_rw [hr, ← Finset.mul_sum]
    ring
  simp_rw [hterm, irredRep_first_orthogonality]
  rw [Finset.sum_eq_single ρ₀]
  · rw [if_pos rfl, mul_one]; rfl
  · intro ρ _ hne
    rw [if_neg (Ne.symm hne), mul_zero]
  · intro h
    exact False.elim (h (Finset.mem_univ ρ₀))

/-! ### Section 2. Equivariant complex vector bundles and the convolution algebra `K_G(X × X)` -/

/-- A finite-dimensional `G`-equivariant complex vector bundle on a `G`-set `X` (following
G. Lusztig, arXiv:2510.21499, Section 0.1): a family of finite-dimensional complex vector spaces
`(V_x)_{x ∈ X}` equipped with `ℂ`-linear equivariant transport maps `V_x →ₗ[ℂ] V_y` for every
`g : G` with `g • x = y`, satisfying identity and associativity. -/
structure EquivBundle (G X : Type*) [Group G] [MulAction G X] where
  /-- Fiber vector space `V_x` at `x : X`. -/
  fiber : X → Type
  /-- Additive commutative group structure on `V_x`. -/
  instAddCommGroup : ∀ x : X, AddCommGroup (fiber x)
  /-- Complex vector space structure on `V_x`. -/
  instModule : ∀ x : X, Module ℂ (fiber x)
  /-- Finite-dimensionality of `V_x` over `ℂ`. -/
  instFinite : ∀ x : X, Module.Finite ℂ (fiber x)
  /-- Equivariant linear transport `V_x →ₗ[ℂ] V_y` along `g : G` with `g • x = y`. -/
  transport : ∀ (g : G) (x y : X), g • x = y → (fiber x →ₗ[ℂ] fiber y)
  /-- Identity transport is the identity linear map on every fiber. -/
  transport_one : ∀ x : X, transport 1 x x (one_smul G x) = LinearMap.id
  /-- Composition of transports corresponds to group multiplication. -/
  transport_mul : ∀ (g₁ g₂ : G) (x y z : X) (h₂ : g₂ • x = y) (h₁ : g₁ • y = z),
    (transport g₁ y z h₁).comp (transport g₂ x y h₂) =
      transport (g₁ * g₂) x z ((mul_smul g₁ g₂ x).trans ((congrArg (g₁ • ·) h₂).trans h₁))

instance equivBundleFiberAddCommGroup {G X : Type*} [Group G] [MulAction G X]
    (V : EquivBundle G X) (x : X) : AddCommGroup (V.fiber x) :=
  V.instAddCommGroup x

instance equivBundleFiberModule {G X : Type*} [Group G] [MulAction G X]
    (V : EquivBundle G X) (x : X) : Module ℂ (V.fiber x) :=
  V.instModule x

instance equivBundleFiberFinite {G X : Type*} [Group G] [MulAction G X]
    (V : EquivBundle G X) (x : X) : Module.Finite ℂ (V.fiber x) :=
  V.instFinite x

/-- Fiber trace `tr(g | V_x)` for `g : G` fixing `x : X` (and `0` when `g • x ≠ x`). -/
noncomputable def EquivBundle.fiberTrace {G X : Type*} [Group G] [MulAction G X] [DecidableEq X]
    (V : EquivBundle G X) (g : G) (x : X) : ℂ :=
  if h : g • x = x then LinearMap.trace ℂ (V.fiber x) (V.transport g x x h) else 0

/-- The isotropy representation of `MulAction.stabilizer G x` on the fiber `V_x`. -/
def EquivBundle.stabRep {G X : Type*} [Group G] [MulAction G X]
    (V : EquivBundle G X) (x : X) : ComplexRep ↥(MulAction.stabilizer G x) where
  space := V.fiber x
  instAddCommGroup := inferInstance
  instModule := inferInstance
  instFinite := inferInstance
  rho :=
    { toFun := fun s => V.transport s.1 x x s.2
      map_one' := V.transport_one x
      map_mul' := fun s₁ s₂ => (V.transport_mul s₁.1 s₂.1 x x x s₂.2 s₁.2).symm }

/-- A `G`-equivariant morphism of equivariant complex vector bundles on `X`. -/
structure EquivBundleHom {G X : Type*} [Group G] [MulAction G X]
    (V W : EquivBundle G X) where
  /-- Fiberwise `ℂ`-linear maps `f_x : V_x →ₗ[ℂ] W_x`. -/
  app : ∀ x : X, V.fiber x →ₗ[ℂ] W.fiber x
  /-- Commutation with equivariant transport maps. -/
  comm : ∀ (g : G) (x y : X) (h : g • x = y),
    (app y).comp (V.transport g x y h) = (W.transport g x y h).comp (app x)

/-- Submodule of `∀ x, V_x →ₗ[ℂ] W_x` consisting of `G`-equivariant bundle morphisms. -/
def bundleHomSubmodule {G X : Type*} [Group G] [MulAction G X]
    (V W : EquivBundle G X) : Submodule ℂ (∀ x : X, V.fiber x →ₗ[ℂ] W.fiber x) where
  carrier := {f | ∀ (g : G) (x y : X) (h : g • x = y),
    (f y).comp (V.transport g x y h) = (W.transport g x y h).comp (f x)}
  zero_mem' g x y h :=
    (LinearMap.zero_comp (V.transport g x y h)).trans
      (LinearMap.comp_zero (W.transport g x y h)).symm
  add_mem' {f₁ f₂} h₁ h₂ g x y h :=
    (LinearMap.add_comp (V.transport g x y h) (f₂ y) (f₁ y)).trans
      ((congrArg₂ (· + ·) (h₁ g x y h) (h₂ g x y h)).trans
        (LinearMap.comp_add (f₁ x) (f₂ x) (W.transport g x y h)).symm)
  smul_mem' c {f} hf g x y h :=
    (LinearMap.smul_comp c (f y) (V.transport g x y h)).trans
      ((congrArg (c • ·) (hf g x y h)).trans
        (LinearMap.comp_smul (W.transport g x y h) c (f x)).symm)

/-- A `G`-equivariant isomorphism between two equivariant complex vector bundles on `X`. -/
structure EquivBundleEquiv {G X : Type*} [Group G] [MulAction G X]
    (V W : EquivBundle G X) where
  /-- Fiberwise `ℂ`-linear equivalences `e_x : V_x ≃ₗ[ℂ] W_x`. -/
  app : ∀ x : X, V.fiber x ≃ₗ[ℂ] W.fiber x
  /-- Equivariance with respect to transport maps. -/
  comm : ∀ (g : G) (x y : X) (h : g • x = y) (v : V.fiber x),
    app y (V.transport g x y h v) = W.transport g x y h (app x v)

/-- Identity isomorphism of an equivariant bundle. -/
def EquivBundleEquiv.refl {G X : Type*} [Group G] [MulAction G X] (V : EquivBundle G X) :
    EquivBundleEquiv V V where
  app x := LinearEquiv.refl ℂ (V.fiber x)
  comm _ _ _ _ _ := rfl

/-- Inverse of an isomorphism of equivariant bundles. -/
def EquivBundleEquiv.symm {G X : Type*} [Group G] [MulAction G X] {V W : EquivBundle G X}
    (e : EquivBundleEquiv V W) : EquivBundleEquiv W V where
  app x := (e.app x).symm
  comm g x y h w :=
    (e.app y).injective
      (((e.app y).apply_symm_apply _).trans
        ((e.comm g x y h ((e.app x).symm w)).trans
          (congrArg (W.transport g x y h) ((e.app x).apply_symm_apply w))).symm)

/-- Composition of isomorphisms of equivariant bundles. -/
def EquivBundleEquiv.trans {G X : Type*} [Group G] [MulAction G X] {U V W : EquivBundle G X}
    (e₁ : EquivBundleEquiv U V) (e₂ : EquivBundleEquiv V W) : EquivBundleEquiv U W where
  app x := (e₁.app x).trans (e₂.app x)
  comm g x y h u := (congrArg (e₂.app y) (e₁.comm g x y h u)).trans (e₂.comm g x y h _)

/-- A `G`-equivariant subbundle of `V`: a family of subspaces `U_x ≤ V_x` invariant under all
transport maps. -/
def EquivBundle.IsSubbundle {G X : Type*} [Group G] [MulAction G X]
    (V : EquivBundle G X) (U : ∀ x : X, Submodule ℂ (V.fiber x)) : Prop :=
  ∀ (g : G) (x y : X) (h : g • x = y), ∀ u ∈ U x, V.transport g x y h u ∈ U y

/-- A `G`-equivariant complex vector bundle `V` on `X` is irreducible if some fiber is nonzero and
every `G`-equivariant subbundle is either `⊥` everywhere or `⊤` everywhere. -/
def EquivBundle.IsIrreducible {G X : Type*} [Group G] [MulAction G X]
    (V : EquivBundle G X) : Prop :=
  (∃ x : X, Nontrivial (V.fiber x)) ∧
    ∀ U : ∀ x : X, Submodule ℂ (V.fiber x), V.IsSubbundle U →
      (∀ x : X, U x = ⊥) ∨ (∀ x : X, U x = ⊤)

/-- The zero `G`-equivariant vector bundle on `X`. -/
def EquivBundle.zero (G X : Type*) [Group G] [MulAction G X] : EquivBundle G X where
  fiber _ := PUnit
  instAddCommGroup _ := inferInstance
  instModule _ := inferInstance
  instFinite _ := inferInstance
  transport _ _ _ _ := 0
  transport_one _ := LinearMap.ext fun _ => rfl
  transport_mul _ _ _ _ _ _ _ := LinearMap.ext fun _ => rfl

/-- Direct sum `V ⊕ W` of two `G`-equivariant complex vector bundles on `X`. -/
def EquivBundle.directSum {G X : Type*} [Group G] [MulAction G X]
    (V W : EquivBundle G X) : EquivBundle G X where
  fiber x := V.fiber x × W.fiber x
  instAddCommGroup _ := inferInstance
  instModule _ := inferInstance
  instFinite _ := inferInstance
  transport g x y h := LinearMap.prodMap (V.transport g x y h) (W.transport g x y h)
  transport_one x :=
    LinearMap.ext fun p =>
      Prod.ext (LinearMap.congr_fun (V.transport_one x) p.1)
        (LinearMap.congr_fun (W.transport_one x) p.2)
  transport_mul g₁ g₂ x y z h₂ h₁ :=
    LinearMap.ext fun p =>
      Prod.ext (LinearMap.congr_fun (V.transport_mul g₁ g₂ x y z h₂ h₁) p.1)
        (LinearMap.congr_fun (W.transport_mul g₁ g₂ x y z h₂ h₁) p.2)

/-- The multiplicative-unit diagonal `G`-equivariant line bundle `1_X` on `X × X`, with fiber `ℂ`
on the diagonal `{(x, x) : x ∈ X}` (carrying trivial stabilizer action) and `0` off the diagonal. -/
def EquivBundle.diagonal (G X : Type*) [Group G] [MulAction G X] : EquivBundle G (X × X) where
  fiber p := PLift (p.1 = p.2) → ℂ
  instAddCommGroup _ := inferInstance
  instModule _ := inferInstance
  instFinite _ := inferInstance
  transport g _ _ hpq :=
    { toFun := fun f hq =>
        f ⟨MulAction.injective g
          ((Prod.mk.inj hpq).1.trans (hq.down.trans (Prod.mk.inj hpq).2.symm))⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  transport_one _ := LinearMap.ext fun _ => rfl
  transport_mul _ _ _ _ _ _ _ := LinearMap.ext fun _ => rfl

/-- Convolution product `V ⋆ W` of two `G`-equivariant complex vector bundles on `X × X` (for a
finite `G`-set `X`), with fiber `(V ⋆ W)_{x, z} = ⊕_{y ∈ X} V_{x, y} ⊗_ℂ W_{y, z}` (G. Lusztig,
arXiv:2510.21499, Section 0.1). -/
noncomputable def EquivBundle.conv {G : Type*} {X : Type} [Group G] [Fintype X] [MulAction G X]
    (V W : EquivBundle G (X × X)) : EquivBundle G (X × X) where
  fiber p := ∀ y : X, V.fiber (p.1, y) ⊗[ℂ] W.fiber (y, p.2)
  instAddCommGroup _ := inferInstance
  instModule _ := inferInstance
  instFinite _ := inferInstance
  transport g p q hpq :=
    { toFun := fun f y =>
        TensorProduct.map
          (V.transport g (p.1, g⁻¹ • y) (q.1, y)
            (Prod.ext (Prod.mk.inj hpq).1 (smul_inv_smul g y)))
          (W.transport g (g⁻¹ • y, p.2) (y, q.2)
            (Prod.ext (smul_inv_smul g y) (Prod.mk.inj hpq).2))
          (f (g⁻¹ • y))
      map_add' := fun f₁ f₂ => funext fun y => map_add _ (f₁ (g⁻¹ • y)) (f₂ (g⁻¹ • y))
      map_smul' := fun c f => funext fun y => map_smul _ c (f (g⁻¹ • y)) }
  transport_one p :=
    LinearMap.ext fun f =>
      funext fun y =>
        let h1 : (1 : G)⁻¹ • y = y := (congrArg (· • y) inv_one).trans (one_smul G y)
        @Eq.ndrec X y
          (fun y' => ∀ hy' : (1 : G) • y' = y,
            TensorProduct.map
              (V.transport 1 (p.1, y') (p.1, y) (Prod.ext (one_smul G p.1) hy'))
              (W.transport 1 (y', p.2) (y, p.2) (Prod.ext hy' (one_smul G p.2)))
              (f y') = f y)
          (fun _ =>
            congrFun (congrArg DFunLike.coe
              ((congrArg₂ TensorProduct.map (V.transport_one (p.1, y))
                (W.transport_one (y, p.2))).trans TensorProduct.map_id)) (f y))
          ((1 : G)⁻¹ • y) h1.symm (smul_inv_smul (1 : G) y)
  transport_mul g₁ g₂ p q r h₂ h₁ :=
    LinearMap.ext fun f =>
      funext fun z =>
        let hmul : g₂⁻¹ • (g₁⁻¹ • z) = (g₁ * g₂)⁻¹ • z :=
          (mul_smul g₂⁻¹ g₁⁻¹ z).symm.trans (congrArg (· • z) (mul_inv_rev g₁ g₂).symm)
        let hstep :
            TensorProduct.map
              (V.transport g₁ (q.1, g₁⁻¹ • z) (r.1, z)
                (Prod.ext (Prod.mk.inj h₁).1 (smul_inv_smul g₁ z)))
              (W.transport g₁ (g₁⁻¹ • z, q.2) (z, r.2)
                (Prod.ext (smul_inv_smul g₁ z) (Prod.mk.inj h₁).2))
              (TensorProduct.map
                (V.transport g₂ (p.1, g₂⁻¹ • (g₁⁻¹ • z)) (q.1, g₁⁻¹ • z)
                  (Prod.ext (Prod.mk.inj h₂).1 (smul_inv_smul g₂ (g₁⁻¹ • z))))
                (W.transport g₂ (g₂⁻¹ • (g₁⁻¹ • z), p.2) (g₁⁻¹ • z, q.2)
                  (Prod.ext (smul_inv_smul g₂ (g₁⁻¹ • z)) (Prod.mk.inj h₂).2))
                (f (g₂⁻¹ • (g₁⁻¹ • z)))) =
            TensorProduct.map
              (V.transport (g₁ * g₂) (p.1, g₂⁻¹ • (g₁⁻¹ • z)) (r.1, z)
                (Prod.ext ((mul_smul g₁ g₂ p.1).trans
                  ((congrArg (g₁ • ·) (Prod.mk.inj h₂).1).trans (Prod.mk.inj h₁).1))
                  ((mul_smul g₁ g₂ _).trans
                    ((congrArg (g₁ • ·) (smul_inv_smul g₂ (g₁⁻¹ • z))).trans
                      (smul_inv_smul g₁ z)))))
              (W.transport (g₁ * g₂) (g₂⁻¹ • (g₁⁻¹ • z), p.2) (z, r.2)
                (Prod.ext ((mul_smul g₁ g₂ _).trans
                  ((congrArg (g₁ • ·) (smul_inv_smul g₂ (g₁⁻¹ • z))).trans
                    (smul_inv_smul g₁ z)))
                  ((mul_smul g₁ g₂ p.2).trans
                    ((congrArg (g₁ • ·) (Prod.mk.inj h₂).2).trans (Prod.mk.inj h₁).2))))
              (f (g₂⁻¹ • (g₁⁻¹ • z))) :=
          (LinearMap.congr_fun
            (TensorProduct.map_comp
              (V.transport g₁ (q.1, g₁⁻¹ • z) (r.1, z)
                (Prod.ext (Prod.mk.inj h₁).1 (smul_inv_smul g₁ z)))
              (W.transport g₁ (g₁⁻¹ • z, q.2) (z, r.2)
                (Prod.ext (smul_inv_smul g₁ z) (Prod.mk.inj h₁).2))
              (V.transport g₂ (p.1, g₂⁻¹ • (g₁⁻¹ • z)) (q.1, g₁⁻¹ • z)
                (Prod.ext (Prod.mk.inj h₂).1 (smul_inv_smul g₂ (g₁⁻¹ • z))))
              (W.transport g₂ (g₂⁻¹ • (g₁⁻¹ • z), p.2) (g₁⁻¹ • z, q.2)
                (Prod.ext (smul_inv_smul g₂ (g₁⁻¹ • z)) (Prod.mk.inj h₂).2))).symm
            (f (g₂⁻¹ • (g₁⁻¹ • z)))).trans
            (congrFun (congrArg DFunLike.coe
              (congrArg₂ TensorProduct.map
                (V.transport_mul g₁ g₂ (p.1, g₂⁻¹ • (g₁⁻¹ • z)) (q.1, g₁⁻¹ • z) (r.1, z)
                  (Prod.ext (Prod.mk.inj h₂).1 (smul_inv_smul g₂ (g₁⁻¹ • z)))
                  (Prod.ext (Prod.mk.inj h₁).1 (smul_inv_smul g₁ z)))
                (W.transport_mul g₁ g₂ (g₂⁻¹ • (g₁⁻¹ • z), p.2) (g₁⁻¹ • z, q.2) (z, r.2)
                  (Prod.ext (smul_inv_smul g₂ (g₁⁻¹ • z)) (Prod.mk.inj h₂).2)
                  (Prod.ext (smul_inv_smul g₁ z) (Prod.mk.inj h₁).2))))
              (f (g₂⁻¹ • (g₁⁻¹ • z))))
        hstep.trans
          (@Eq.ndrec X ((g₁ * g₂)⁻¹ • z)
            (fun w => ∀ hw : (g₁ * g₂) • w = z,
              TensorProduct.map
                (V.transport (g₁ * g₂) (p.1, w) (r.1, z)
                  (Prod.ext ((mul_smul g₁ g₂ p.1).trans
                    ((congrArg (g₁ • ·) (Prod.mk.inj h₂).1).trans (Prod.mk.inj h₁).1)) hw))
                (W.transport (g₁ * g₂) (w, p.2) (z, r.2)
                  (Prod.ext hw ((mul_smul g₁ g₂ p.2).trans
                    ((congrArg (g₁ • ·) (Prod.mk.inj h₂).2).trans (Prod.mk.inj h₁).2))))
                (f w) =
              TensorProduct.map
                (V.transport (g₁ * g₂) (p.1, (g₁ * g₂)⁻¹ • z) (r.1, z)
                  (Prod.ext ((mul_smul g₁ g₂ p.1).trans
                    ((congrArg (g₁ • ·) (Prod.mk.inj h₂).1).trans (Prod.mk.inj h₁).1))
                    (smul_inv_smul (g₁ * g₂) z)))
                (W.transport (g₁ * g₂) ((g₁ * g₂)⁻¹ • z, p.2) (z, r.2)
                  (Prod.ext (smul_inv_smul (g₁ * g₂) z)
                    ((mul_smul g₁ g₂ p.2).trans
                      ((congrArg (g₁ • ·) (Prod.mk.inj h₂).2).trans (Prod.mk.inj h₁).2))))
                (f ((g₁ * g₂)⁻¹ • z)))
            (fun _ => rfl) (g₂⁻¹ • (g₁⁻¹ • z)) hmul.symm
            ((mul_smul g₁ g₂ _).trans
              ((congrArg (g₁ • ·) (smul_inv_smul g₂ (g₁⁻¹ • z))).trans
                (smul_inv_smul g₁ z))))

/-- Left convolution action `V ⋆ F` of a `G`-equivariant bundle `V` on `X × X` on an
`H`-equivariant bundle `F` on `X` (for any subgroup `H ≤ G`), producing an `H`-equivariant bundle
on `X` with fiber `(V ⋆ F)_x = ⊕_{y ∈ X} V_{x, y} ⊗_ℂ F_y`. -/
noncomputable def EquivBundle.convAct {G : Type*} {X : Type} [Group G] [Fintype X] [MulAction G X]
    (H : Subgroup G) (V : EquivBundle G (X × X)) (F : EquivBundle ↥H X) : EquivBundle ↥H X where
  fiber x := ∀ y : X, V.fiber (x, y) ⊗[ℂ] F.fiber y
  instAddCommGroup _ := inferInstance
  instModule _ := inferInstance
  instFinite _ := inferInstance
  transport h x x' hx :=
    { toFun := fun f y =>
        TensorProduct.map
          (V.transport h.1 (x, h⁻¹ • y) (x', y) (Prod.ext hx (smul_inv_smul h y)))
          (F.transport h (h⁻¹ • y) y (smul_inv_smul h y))
          (f (h⁻¹ • y))
      map_add' := fun f₁ f₂ => funext fun y => map_add _ (f₁ (h⁻¹ • y)) (f₂ (h⁻¹ • y))
      map_smul' := fun c f => funext fun y => map_smul _ c (f (h⁻¹ • y)) }
  transport_one x :=
    LinearMap.ext fun f =>
      funext fun y =>
        let h1 : (1 : ↥H)⁻¹ • y = y := (congrArg (· • y) inv_one).trans (one_smul ↥H y)
        @Eq.ndrec X y
          (fun y' => ∀ hy' : (1 : G) • y' = y, ∀ hyH : (1 : ↥H) • y' = y,
            TensorProduct.map
              (V.transport 1 (x, y') (x, y) (Prod.ext (one_smul G x) hy'))
              (F.transport 1 y' y hyH) (f y') = f y)
          (fun _ _ =>
            congrFun (congrArg DFunLike.coe
              ((congrArg₂ TensorProduct.map (V.transport_one (x, y)) (F.transport_one y)).trans
                TensorProduct.map_id)) (f y))
          ((1 : ↥H)⁻¹ • y) h1.symm (smul_inv_smul (1 : G) y) (smul_inv_smul (1 : ↥H) y)
  transport_mul h₁ h₂ x y z h₂x h₁y :=
    LinearMap.ext fun f =>
      funext fun w =>
        let hmul : h₂⁻¹ • (h₁⁻¹ • w) = (h₁ * h₂)⁻¹ • w :=
          (mul_smul h₂⁻¹ h₁⁻¹ w).symm.trans (congrArg (· • w) (mul_inv_rev h₁ h₂).symm)
        let hcomp :
            TensorProduct.map
              (V.transport h₁.1 (y, h₁⁻¹ • w) (z, w) (Prod.ext h₁y (smul_inv_smul h₁ w)))
              (F.transport h₁ (h₁⁻¹ • w) w (smul_inv_smul h₁ w))
              (TensorProduct.map
                (V.transport h₂.1 (x, h₂⁻¹ • (h₁⁻¹ • w)) (y, h₁⁻¹ • w)
                  (Prod.ext h₂x (smul_inv_smul h₂ (h₁⁻¹ • w))))
                (F.transport h₂ (h₂⁻¹ • (h₁⁻¹ • w)) (h₁⁻¹ • w)
                  (smul_inv_smul h₂ (h₁⁻¹ • w)))
                (f (h₂⁻¹ • (h₁⁻¹ • w)))) =
            TensorProduct.map
              (V.transport (h₁ * h₂).1 (x, h₂⁻¹ • (h₁⁻¹ • w)) (z, w)
                (Prod.ext ((mul_smul h₁.1 h₂.1 x).trans ((congrArg (h₁.1 • ·) h₂x).trans h₁y))
                  ((mul_smul h₁.1 h₂.1 _).trans
                    ((congrArg (h₁.1 • ·) (smul_inv_smul h₂ (h₁⁻¹ • w))).trans
                      (smul_inv_smul h₁ w)))))
              (F.transport (h₁ * h₂) (h₂⁻¹ • (h₁⁻¹ • w)) w
                ((mul_smul h₁ h₂ _).trans
                  ((congrArg (h₁ • ·) (smul_inv_smul h₂ (h₁⁻¹ • w))).trans
                    (smul_inv_smul h₁ w))))
              (f (h₂⁻¹ • (h₁⁻¹ • w))) :=
          (LinearMap.congr_fun
            (TensorProduct.map_comp _ _ _ _).symm (f (h₂⁻¹ • (h₁⁻¹ • w)))).trans
            (congrFun (congrArg DFunLike.coe
              (congrArg₂ TensorProduct.map
                (V.transport_mul h₁.1 h₂.1 (x, h₂⁻¹ • (h₁⁻¹ • w)) (y, h₁⁻¹ • w) (z, w)
                  (Prod.ext h₂x (smul_inv_smul h₂ (h₁⁻¹ • w)))
                  (Prod.ext h₁y (smul_inv_smul h₁ w)))
                (F.transport_mul h₁ h₂ (h₂⁻¹ • (h₁⁻¹ • w)) (h₁⁻¹ • w) w
                  (smul_inv_smul h₂ (h₁⁻¹ • w)) (smul_inv_smul h₁ w))))
              (f (h₂⁻¹ • (h₁⁻¹ • w))))
        hcomp.trans
          (@Eq.ndrec X ((h₁ * h₂)⁻¹ • w)
            (fun u => ∀ huG : (h₁ * h₂).1 • u = w, ∀ huH : (h₁ * h₂) • u = w,
              TensorProduct.map
                (V.transport (h₁ * h₂).1 (x, u) (z, w)
                  (Prod.ext ((mul_smul h₁.1 h₂.1 x).trans
                    ((congrArg (h₁.1 • ·) h₂x).trans h₁y)) huG))
                (F.transport (h₁ * h₂) u w huH) (f u) =
              TensorProduct.map
                (V.transport (h₁ * h₂).1 (x, (h₁ * h₂)⁻¹ • w) (z, w)
                  (Prod.ext ((mul_smul h₁.1 h₂.1 x).trans ((congrArg (h₁.1 • ·) h₂x).trans h₁y))
                    (smul_inv_smul (h₁ * h₂).1 w)))
                (F.transport (h₁ * h₂) ((h₁ * h₂)⁻¹ • w) w (smul_inv_smul (h₁ * h₂) w))
                (f ((h₁ * h₂)⁻¹ • w)))
            (fun _ _ => rfl) (h₂⁻¹ • (h₁⁻¹ • w)) hmul.symm
            ((mul_smul h₁.1 h₂.1 _).trans
              ((congrArg (h₁.1 • ·) (smul_inv_smul h₂ (h₁⁻¹ • w))).trans
                (smul_inv_smul h₁ w)))
            ((mul_smul h₁ h₂ _).trans
              ((congrArg (h₁ • ·) (smul_inv_smul h₂ (h₁⁻¹ • w))).trans
                (smul_inv_smul h₁ w))))

/-- Predicate asserting that `(H, H')` is a normal subgroup pair in `G`, i.e., `H ≤ H' ≤ G` and `H`
is normal in `H'` (as in G. Lusztig, Represent. Theory 23 (2019), Section 0.2(b)). -/
def IsNormalPair {G : Type*} [Group G] (H H' : Subgroup G) : Prop :=
  H ≤ H' ∧ ∀ h ∈ H, ∀ g ∈ H', g * h * g⁻¹ ∈ H

/-- Normalizer pushforward `g_* F` of an `H`-equivariant vector bundle `F` on `X` by an element
`g ∈ G` normalizing `H`, with fiber `(g_* F)_x = F_{g⁻¹ • x}` and conjugated `H`-action
`h ↦ α^F_{g⁻¹ h g}`. -/
def EquivBundle.conjPush {G X : Type*} [Group G] [MulAction G X] (H : Subgroup G)
    (g : G) (hg : ∀ h ∈ H, g⁻¹ * h * g ∈ H) (F : EquivBundle ↥H X) : EquivBundle ↥H X where
  fiber x := F.fiber (g⁻¹ • x)
  instAddCommGroup _ := inferInstance
  instModule _ := inferInstance
  instFinite _ := inferInstance
  transport h x y hxy :=
    F.transport ⟨g⁻¹ * h.1 * g, hg h.1 h.2⟩ (g⁻¹ • x) (g⁻¹ • y)
      ((mul_smul (g⁻¹ * h.1) g (g⁻¹ • x)).trans
        ((congrArg ((g⁻¹ * h.1) • ·) (smul_inv_smul g x)).trans
          ((mul_smul g⁻¹ h.1 x).trans (congrArg (g⁻¹ • ·) hxy))))
  transport_one x :=
    let h1 : (⟨g⁻¹ * (1 : ↥H).1 * g, hg 1 H.one_mem⟩ : ↥H) = 1 :=
      Subtype.ext ((congrArg (· * g) (mul_one g⁻¹)).trans (inv_mul_cancel g))
    @Eq.ndrec ↥H 1
      (fun h₀ => ∀ hp : h₀ • (g⁻¹ • x) = g⁻¹ • x,
        F.transport h₀ (g⁻¹ • x) (g⁻¹ • x) hp = LinearMap.id)
      (fun _ => F.transport_one (g⁻¹ • x))
      ⟨g⁻¹ * (1 : ↥H).1 * g, hg 1 H.one_mem⟩ h1.symm _
  transport_mul h₁ h₂ x y z _ _ :=
    let hm : (⟨g⁻¹ * h₁.1 * g, hg h₁.1 h₁.2⟩ : ↥H) * ⟨g⁻¹ * h₂.1 * g, hg h₂.1 h₂.2⟩ =
        ⟨g⁻¹ * (h₁ * h₂).1 * g, hg (h₁ * h₂).1 (h₁ * h₂).2⟩ :=
      Subtype.ext
        ((mul_assoc (g⁻¹ * h₁.1) g (g⁻¹ * h₂.1 * g)).trans
          ((congrArg ((g⁻¹ * h₁.1) * ·)
            ((mul_assoc g (g⁻¹ * h₂.1) g).symm.trans
              (congrArg (· * g)
                ((mul_assoc g g⁻¹ h₂.1).symm.trans
                  ((congrArg (· * h₂.1) (mul_inv_cancel g)).trans (one_mul h₂.1)))))).trans
            ((mul_assoc (g⁻¹ * h₁.1) h₂.1 g).symm.trans
              (congrArg (· * g) (mul_assoc g⁻¹ h₁.1 h₂.1)))))
    (F.transport_mul ⟨g⁻¹ * h₁.1 * g, hg h₁.1 h₁.2⟩ ⟨g⁻¹ * h₂.1 * g, hg h₂.1 h₂.2⟩
      (g⁻¹ • x) (g⁻¹ • y) (g⁻¹ • z) _ _).trans
      (@Eq.ndrec ↥H
        ((⟨g⁻¹ * h₁.1 * g, hg h₁.1 h₁.2⟩ : ↥H) * ⟨g⁻¹ * h₂.1 * g, hg h₂.1 h₂.2⟩)
        (fun h₀ => ∀ hp₁ : ((⟨g⁻¹ * h₁.1 * g, hg h₁.1 h₁.2⟩ : ↥H) *
            ⟨g⁻¹ * h₂.1 * g, hg h₂.1 h₂.2⟩) • (g⁻¹ • x) = g⁻¹ • z,
          ∀ hp₂ : h₀ • (g⁻¹ • x) = g⁻¹ • z,
            F.transport ((⟨g⁻¹ * h₁.1 * g, hg h₁.1 h₁.2⟩ : ↥H) *
              ⟨g⁻¹ * h₂.1 * g, hg h₂.1 h₂.2⟩) (g⁻¹ • x) (g⁻¹ • z) hp₁ =
              F.transport h₀ (g⁻¹ • x) (g⁻¹ • z) hp₂)
        (fun _ _ => rfl) _ hm _ _)

/-- Isomorphism setoid on all finite-dimensional `G`-equivariant complex vector bundles on `X`. -/
def bundleSetoid (G X : Type*) [Group G] [MulAction G X] : Setoid (EquivBundle G X) where
  r V W := Nonempty (EquivBundleEquiv V W)
  iseqv :=
    { refl := fun V => ⟨EquivBundleEquiv.refl V⟩
      symm := fun ⟨e⟩ => ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩ }

/-- Isomorphism setoid on irreducible `G`-equivariant complex vector bundles on `X`. -/
def irredBundleSetoid (G X : Type*) [Group G] [MulAction G X] :
    Setoid {V : EquivBundle G X // V.IsIrreducible} where
  r V W := Nonempty (EquivBundleEquiv V.1 W.1)
  iseqv :=
    { refl := fun V => ⟨EquivBundleEquiv.refl V.1⟩
      symm := fun ⟨e⟩ => ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩ }

/-- The set `B_G(X)` of isomorphism classes of irreducible `G`-equivariant complex vector bundles
on `X`; for `X × X` this indexes Lusztig's canonical basis `0.1(a)` of `K_G(X × X)`. -/
def IrredBundleClass (G X : Type*) [Group G] [MulAction G X] :=
  Quotient (irredBundleSetoid G X)

/-- A short exact sequence `0 → V → U → W → 0` of `G`-equivariant complex vector bundles on `X`. -/
structure BundleShortExact {G X : Type*} [Group G] [MulAction G X]
    (V U W : EquivBundle G X) : Prop where
  /-- Existence of fiberwise exact `G`-equivariant bundle morphisms `i : V → U` and `p : U → W`. -/
  exists_exact :
    ∃ (i : EquivBundleHom V U) (p : EquivBundleHom U W),
      (∀ x : X, Function.Injective (i.app x)) ∧
      (∀ x : X, Function.Surjective (p.app x)) ∧
      (∀ x : X, LinearMap.range (i.app x) = LinearMap.ker (p.app x))

/-- Subgroup of relations in the free abelian group on isomorphism classes of `G`-equivariant
complex vector bundles on `X` generated by `[U] - [V] - [W]` for all short exact sequences
`0 → V → U → W → 0`. -/
def kgRelSubgroup (G X : Type*) [Group G] [MulAction G X] :
    AddSubgroup (FreeAbelianGroup (Quotient (bundleSetoid G X))) :=
  AddSubgroup.closure
    {r | ∃ V U W : EquivBundle G X, BundleShortExact V U W ∧
      r = FreeAbelianGroup.of (Quotient.mk (bundleSetoid G X) U) -
        FreeAbelianGroup.of (Quotient.mk (bundleSetoid G X) V) -
        FreeAbelianGroup.of (Quotient.mk (bundleSetoid G X) W)}

/-- The equivariant Grothendieck group `K_G(X)` of finite-dimensional `G`-equivariant complex
vector bundles on `X`. -/
def KGGroup (G X : Type*) [Group G] [MulAction G X] :=
  FreeAbelianGroup (Quotient (bundleSetoid G X)) ⧸ kgRelSubgroup G X

instance kgGroupAddCommGroup (G X : Type*) [Group G] [MulAction G X] :
    AddCommGroup (KGGroup G X) :=
  QuotientAddGroup.Quotient.addCommGroup (kgRelSubgroup G X)

/-- The Grothendieck class `[V] ∈ K_G(X)` of a `G`-equivariant complex vector bundle `V`. -/
def KGGroup.classOf {G X : Type*} [Group G] [MulAction G X] (V : EquivBundle G X) :
    KGGroup G X :=
  QuotientAddGroup.mk (FreeAbelianGroup.of (Quotient.mk (bundleSetoid G X) V))

/-- Multiplicity `dim_ℂ Hom_G(b, V)` of an irreducible bundle class `b : IrredBundleClass G X` in
an equivariant bundle `V`. -/
noncomputable def IrredBundleClass.multiplicity {G X : Type*} [Group G] [Fintype X] [MulAction G X]
    (b : IrredBundleClass G X) (V : EquivBundle G X) : ℕ :=
  Quotient.liftOn b (fun B => Module.finrank ℂ ↥(bundleHomSubmodule B.1 V)) fun _ _ ⟨e⟩ =>
    LinearEquiv.finrank_eq
      { toFun := fun f =>
          ⟨fun x => (f.1 x).comp (e.app x).symm.toLinearMap, fun g x y h =>
            LinearMap.ext fun v₂ =>
              (congrArg (f.1 y) (e.symm.comm g x y h v₂)).trans
                (LinearMap.congr_fun (f.2 g x y h) ((e.app x).symm v₂))⟩
        invFun := fun f =>
          ⟨fun x => (f.1 x).comp (e.app x).toLinearMap, fun g x y h =>
            LinearMap.ext fun v₁ =>
              (congrArg (f.1 y) (e.comm g x y h v₁)).trans
                (LinearMap.congr_fun (f.2 g x y h) (e.app x v₁))⟩
        left_inv := fun f =>
          Subtype.ext (funext fun x => LinearMap.ext fun v₁ =>
            congrArg (f.1 x) ((e.app x).symm_apply_apply v₁))
        right_inv := fun f =>
          Subtype.ext (funext fun x => LinearMap.ext fun v₂ =>
            congrArg (f.1 x) ((e.app x).apply_symm_apply v₂))
        map_add' := fun _ _ => Subtype.ext rfl
        map_smul' := fun _ _ => Subtype.ext rfl }

/-- Chosen representative irreducible bundle for a class `b : IrredBundleClass G X`. -/
noncomputable def IrredBundleClass.rep {G X : Type*} [Group G] [MulAction G X]
    (b : IrredBundleClass G X) : EquivBundle G X :=
  (Quotient.out b).1

/-- Maschke splitting for equivariant vector bundles over a finite group `G` on a `G`-set `X`:
every short exact sequence `0 → V → U → W → 0` splits equivariantly as `U ≅ V ⊕ W`. -/
lemma bundle_shortExact_splits {G X : Type*} [Group G] [Finite G]
    [MulAction G X] {V U W : EquivBundle G X} (h : BundleShortExact V U W) :
    Nonempty (EquivBundleEquiv U (V.directSum W)) := by
  let _ : Fintype G := Fintype.ofFinite G
  have hG0 : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rcases h.exists_exact with ⟨i, p, hinj, hsurj, hexact⟩
  have hex_ret : ∀ x : X, ∃ r : U.fiber x →ₗ[ℂ] V.fiber x, r.comp (i.app x) = LinearMap.id := by
    intro x
    rcases Submodule.exists_isCompl (LinearMap.range (i.app x)) with ⟨C, hC⟩
    let eV : V.fiber x ≃ₗ[ℂ] ↥(LinearMap.range (i.app x)) :=
      LinearEquiv.ofInjective (i.app x) (hinj x)
    let eUC : (↥(LinearMap.range (i.app x)) × ↥C) ≃ₗ[ℂ] U.fiber x :=
      Submodule.prodEquivOfIsCompl _ C hC
    refine ⟨eV.symm.toLinearMap.comp ((LinearMap.fst ℂ _ ↥C).comp eUC.symm.toLinearMap), ?_⟩
    ext v
    have he : eUC (eV v, 0) = i.app x v := add_zero (i.app x v)
    change eV.symm (eUC.symm (i.app x v)).1 = v
    rw [← he, eUC.symm_apply_apply, eV.symm_apply_apply]
  let r₀ : ∀ x : X, U.fiber x →ₗ[ℂ] V.fiber x := fun x =>
    (Classical.indefiniteDescription _ (hex_ret x)).1
  have hr₀ : ∀ x : X, (r₀ x).comp (i.app x) = LinearMap.id := fun x =>
    (Classical.indefiniteDescription _ (hex_ret x)).2
  let r : ∀ x : X, U.fiber x →ₗ[ℂ] V.fiber x := fun x =>
    (Fintype.card G : ℂ)⁻¹ • ∑ g : G,
      (V.transport g⁻¹ (g • x) x (inv_smul_smul g x)).comp
        ((r₀ (g • x)).comp (U.transport g x (g • x) rfl))
  have hr_id : ∀ (x : X) (v : V.fiber x), r x (i.app x v) = v := by
    intro x v
    simp only [r, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.coe_comp,
      Function.comp_apply]
    have hterm : ∀ g : G,
        V.transport g⁻¹ (g • x) x (inv_smul_smul g x)
          (r₀ (g • x) (U.transport g x (g • x) rfl (i.app x v))) = v := by
      intro g
      rw [← LinearMap.comp_apply (U.transport g x (g • x) rfl), ← i.comm g x (g • x) rfl,
        LinearMap.comp_apply, ← LinearMap.comp_apply (r₀ (g • x)), hr₀ (g • x),
        LinearMap.id_apply, ← LinearMap.comp_apply, V.transport_mul]
      have h1 : g⁻¹ * g = 1 := inv_mul_cancel g
      have htr : ∀ hp : (g⁻¹ * g) • x = x,
          V.transport (g⁻¹ * g) x x hp v = v := by
        rw [h1]
        intro _
        exact LinearMap.congr_fun (V.transport_one x) v
      exact htr _
    have hs : (∑ g : G, V.transport g⁻¹ (g • x) x (inv_smul_smul g x)
        (r₀ (g • x) (U.transport g x (g • x) rfl (i.app x v)))) =
        (Fintype.card G : ℂ) • v := by
      calc
        _ = ∑ _g : G, v := Finset.sum_congr rfl fun g _ => hterm g
        _ = Fintype.card G • v := by rw [Finset.sum_const, Finset.card_univ]
        _ = (Fintype.card G : ℂ) • v := (Nat.cast_smul_eq_nsmul ℂ _ v).symm
    rw [hs, smul_smul, inv_mul_cancel₀ hG0, one_smul]
  have hr_comm : ∀ (h : G) (x y : X) (hxy : h • x = y) (u : U.fiber x),
      r y (U.transport h x y hxy u) = V.transport h x y hxy (r x u) := by
    intro h x y hxy u
    subst hxy
    simp only [r, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.coe_comp,
      Function.comp_apply, map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => ?_
    change V.transport g⁻¹ (g • (h • x)) (h • x) _
        (r₀ (g • (h • x)) (U.transport g (h • x) (g • (h • x)) rfl
          (U.transport h x (h • x) rfl u))) =
      V.transport h x (h • x) rfl
        (V.transport (g * h)⁻¹ ((g * h) • x) x _
          (r₀ ((g * h) • x) (U.transport (g * h) x ((g * h) • x) rfl u)))
    have hmulx : (g * h) • x = g • (h • x) := mul_smul g h x
    have hu_eq : U.transport g (h • x) (g • (h • x)) rfl (U.transport h x (h • x) rfl u) =
        U.transport (g * h) x (g • (h • x)) hmulx u :=
      LinearMap.congr_fun (U.transport_mul g h x (h • x) (g • (h • x)) rfl rfl) u
    rw [hu_eq]
    have hsub : ∀ (z : X) (ez2 : g • (h • x) = z) (w : V.fiber z),
        V.transport g⁻¹ z (h • x) (by rw [← ez2, inv_smul_smul]) w =
        V.transport h x (h • x) rfl
          (V.transport (g * h)⁻¹ z x (by
            rw [← ez2, mul_inv_rev, mul_smul, inv_smul_smul, inv_smul_smul]) w) := by
      intro z ez2 w
      symm
      rw [← LinearMap.comp_apply, V.transport_mul]
      have hcast : ∀ (k : G) (hk : k • z = h • x), k = g⁻¹ →
          V.transport k z (h • x) hk w =
            V.transport g⁻¹ z (h • x) (by rw [← ez2, inv_smul_smul]) w := by
        rintro _ _ rfl; rfl
      exact hcast (h * (g * h)⁻¹) _ (by group)
    have hres := hsub (g • (h • x)) rfl
      (r₀ (g • (h • x)) (U.transport (g * h) x (g • (h • x)) hmulx u))
    exact hres.trans (congrArg (V.transport h x (h • x) rfl)
      (@Eq.ndrec X ((g * h) • x)
        (fun z => ∀ (hp : (g * h)⁻¹ • z = x) (hq : (g * h) • x = z),
          V.transport (g * h)⁻¹ z x hp (r₀ z (U.transport (g * h) x z hq u)) =
            V.transport (g * h)⁻¹ ((g * h) • x) x (inv_smul_smul (g * h) x)
              (r₀ ((g * h) • x) (U.transport (g * h) x ((g * h) • x) rfl u)))
        (fun _ _ => rfl) (g • (h • x)) hmulx _ hmulx))
  -- Combine `(r x, p x) : U_x →ₗ[ℂ] V_x × W_x` and verify bijectivity on every fiber.
  have hbij : ∀ x : X, Function.Bijective (fun u : U.fiber x => (r x u, p.app x u)) := by
    intro x
    let φ : U.fiber x →ₗ[ℂ] V.fiber x × W.fiber x := LinearMap.prod (r x) (p.app x)
    refine ⟨?_, ?_⟩
    · intro u₁ u₂ heq
      have hr12 : r x (u₁ - u₂) = 0 := by
        rw [map_sub]
        exact sub_eq_zero.mpr (congrArg Prod.fst heq)
      have hp12 : u₁ - u₂ ∈ LinearMap.ker (p.app x) := by
        rw [LinearMap.mem_ker, map_sub]
        exact sub_eq_zero.mpr (congrArg Prod.snd heq)
      rw [← hexact x] at hp12
      rcases hp12 with ⟨v, hv⟩
      rw [← hv, hr_id x v] at hr12
      rw [hr12, map_zero] at hv
      exact sub_eq_zero.mp hv.symm
    · rintro ⟨v, w⟩
      rcases hsurj x w with ⟨u₀, rfl⟩
      refine ⟨u₀ + i.app x (v - r x u₀), Prod.ext ?_ ?_⟩
      · change r x (u₀ + i.app x (v - r x u₀)) = v
        rw [map_add, hr_id, add_sub_cancel]
      · have hi0 : p.app x (i.app x (v - r x u₀)) = 0 :=
          LinearMap.mem_ker.mp (hexact x ▸ ⟨v - r x u₀, rfl⟩)
        change p.app x (u₀ + i.app x (v - r x u₀)) = p.app x u₀
        rw [map_add, hi0, add_zero]
  refine ⟨{
    app := fun x => LinearEquiv.ofBijective (LinearMap.prod (r x) (p.app x)) (hbij x)
    comm := fun g x y h u =>
      Prod.ext (hr_comm g x y h u) (LinearMap.congr_fun (p.comm g x y h) u) }⟩

/-- Fiber submodule of the induced `G`-equivariant vector bundle `Ind_{G_{x₀}}^G(W)` at `x`. -/
def indSubmodule {G : Type} {X : Type*} [Group G] [MulAction G X] (x₀ : X)
    (W : ComplexRep ↥(MulAction.stabilizer G x₀)) (x : X) :
    Submodule ℂ ({u : G // u • x₀ = x} → W.space) where
  carrier := {f | ∀ (u : {u : G // u • x₀ = x}) (s : ↥(MulAction.stabilizer G x₀)),
    f ⟨u.1 * s.1, (mul_smul u.1 s.1 x₀).trans ((congrArg (u.1 • ·) s.2).trans u.2)⟩ =
      W.rho s⁻¹ (f u)}
  zero_mem' _ _ := (map_zero _).symm
  add_mem' {f₁ f₂} h₁ h₂ u s :=
    (congrArg₂ (· + ·) (h₁ u s) (h₂ u s)).trans (map_add (W.rho s⁻¹) (f₁ u) (f₂ u)).symm
  smul_mem' c {f} hf u s :=
    (congrArg (c • ·) (hf u s)).trans (map_smul (W.rho s⁻¹) c (f u)).symm

/-- Each fiber `indSubmodule x₀ W x` is finite-dimensional over `ℂ`. -/
lemma indSubmodule_finite {G : Type} {X : Type*} [Group G] [MulAction G X] (x₀ : X)
    (W : ComplexRep ↥(MulAction.stabilizer G x₀)) (x : X) :
    Module.Finite ℂ ↥(indSubmodule x₀ W x) := by
  by_cases hex : ∃ u : G, u • x₀ = x
  · rcases hex with ⟨u₀, hu₀⟩
    let ev : ↥(indSubmodule x₀ W x) →ₗ[ℂ] W.space :=
      { toFun := fun f => f.1 ⟨u₀, hu₀⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective ev := fun f₁ f₂ heq => Subtype.ext (funext fun ⟨u, hu⟩ => by
      have hs : u₀⁻¹ * u ∈ MulAction.stabilizer G x₀ := by
        change (u₀⁻¹ * u) • x₀ = x₀; rw [mul_smul, hu, inv_smul_eq_iff, hu₀]
      have h1 := f₁.2 ⟨u₀, hu₀⟩ ⟨u₀⁻¹ * u, hs⟩
      have h2 := f₂.2 ⟨u₀, hu₀⟩ ⟨u₀⁻¹ * u, hs⟩
      have hus : (⟨u₀ * (u₀⁻¹ * u),
          (mul_smul u₀ (u₀⁻¹ * u) x₀).trans ((congrArg (u₀ • ·) hs).trans hu₀)⟩ :
          {v : G // v • x₀ = x}) = ⟨u, hu⟩ := Subtype.ext (mul_inv_cancel_left u₀ u)
      rw [hus] at h1 h2; rw [h1, h2]; exact congrArg (W.rho ⟨u₀⁻¹ * u, hs⟩⁻¹) heq)
    exact Module.Finite.of_injective ev hinj
  · have : IsEmpty {u : G // u • x₀ = x} := ⟨fun ⟨u, hu⟩ => hex ⟨u, hu⟩⟩
    infer_instance

/-- Left translation by `g` maps `indSubmodule x₀ W x` into `indSubmodule x₀ W y` (`g • x = y`). -/
lemma indSubmodule_transport_mem {G : Type} {X : Type*} [Group G] [MulAction G X]
    (x₀ : X) (W : ComplexRep ↥(MulAction.stabilizer G x₀)) (g : G) (x y : X) (hxy : g • x = y)
    (f : ↥(indSubmodule x₀ W x)) :
    (fun u : {u : G // u • x₀ = y} => f.1 ⟨g⁻¹ * u.1,
      (mul_smul g⁻¹ u.1 x₀).trans ((congrArg (g⁻¹ • ·) u.2).trans
        (inv_smul_eq_iff.mpr hxy.symm))⟩) ∈ indSubmodule x₀ W y :=
  fun u s => (congrArg f.1 (Subtype.ext (mul_assoc g⁻¹ u.1 s.1).symm)).trans
    (f.2 ⟨g⁻¹ * u.1, (mul_smul g⁻¹ u.1 x₀).trans ((congrArg (g⁻¹ • ·) u.2).trans
      (inv_smul_eq_iff.mpr hxy.symm))⟩ s)

/-- Induced `G`-equivariant vector bundle `Ind_{G_{x₀}}^G(W)` supported on the `G`-orbit of `x₀`. -/
def indBundle {G : Type} {X : Type*} [Group G] [MulAction G X] (x₀ : X)
    (W : ComplexRep ↥(MulAction.stabilizer G x₀)) : EquivBundle G X where
  fiber x := ↥(indSubmodule x₀ W x)
  instAddCommGroup _ := inferInstance
  instModule _ := inferInstance
  instFinite x := indSubmodule_finite x₀ W x
  transport g x y hxy :=
    { toFun := fun f =>
        ⟨fun u => f.1 ⟨g⁻¹ * u.1,
          (mul_smul g⁻¹ u.1 x₀).trans ((congrArg (g⁻¹ • ·) u.2).trans
            (inv_smul_eq_iff.mpr hxy.symm))⟩,
          indSubmodule_transport_mem x₀ W g x y hxy f⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  transport_one _ := LinearMap.ext fun f => Subtype.ext (funext fun ⟨u, _⟩ =>
    congrArg f.1 (Subtype.ext ((congrArg (· * u) inv_one).trans (one_mul u))))
  transport_mul g₁ g₂ _ _ _ _ _ := LinearMap.ext fun f => Subtype.ext (funext fun ⟨u, _⟩ =>
    congrArg f.1 (Subtype.ext ((mul_assoc g₂⁻¹ g₁⁻¹ u).symm.trans
      (congrArg (· * u) (mul_inv_rev g₁ g₂).symm))))

/-- Fiber evaluation equivalence `(indBundle x₀ W)_{u₀ • x₀} ≃ₗ[ℂ] W.space`. -/
private def indBundleFiberEquiv {G : Type} {X : Type*} [Group G] [MulAction G X] (x₀ : X)
    (W : ComplexRep ↥(MulAction.stabilizer G x₀)) {x : X} (u₀ : G) (hu₀ : u₀ • x₀ = x) :
    (indBundle x₀ W).fiber x ≃ₗ[ℂ] W.space where
  toFun f := f.1 ⟨u₀, hu₀⟩
  invFun w :=
    ⟨fun u => W.rho (⟨u₀⁻¹ * u.1, by
        change (u₀⁻¹ * u.1) • x₀ = x₀
        rw [mul_smul, u.2, inv_smul_eq_iff, hu₀]⟩ : ↥(MulAction.stabilizer G x₀))⁻¹ w,
      fun u s => by
        rw [← Module.End.mul_apply, ← W.rho.map_mul]
        have hgs : (⟨u₀⁻¹ * (u.1 * s.1), by
            change (u₀⁻¹ * (u.1 * s.1)) • x₀ = x₀
            rw [mul_smul, mul_smul, s.2, u.2, inv_smul_eq_iff, hu₀]⟩ :
            ↥(MulAction.stabilizer G x₀))⁻¹ =
          s⁻¹ * (⟨u₀⁻¹ * u.1, by
            change (u₀⁻¹ * u.1) • x₀ = x₀
            rw [mul_smul, u.2, inv_smul_eq_iff, hu₀]⟩ : ↥(MulAction.stabilizer G x₀))⁻¹ := by
          apply Subtype.ext
          change (u₀⁻¹ * (u.1 * s.1))⁻¹ = s.1⁻¹ * (u₀⁻¹ * u.1)⁻¹
          group
        exact congrArg (fun t => W.rho t w) hgs⟩
  left_inv f := by
    apply Subtype.ext
    funext ⟨u, hu⟩
    have hs : u₀⁻¹ * u ∈ MulAction.stabilizer G x₀ := by
      change (u₀⁻¹ * u) • x₀ = x₀
      rw [mul_smul, hu, inv_smul_eq_iff, hu₀]
    have hf := f.2 ⟨u₀, hu₀⟩ ⟨u₀⁻¹ * u, hs⟩
    convert hf.symm using 2
    exact Subtype.ext (mul_inv_cancel_left u₀ u).symm
  right_inv w := by
    have h1 : (⟨u₀⁻¹ * u₀, by
        change (u₀⁻¹ * u₀) • x₀ = x₀
        rw [inv_mul_cancel, one_smul]⟩ : ↥(MulAction.stabilizer G x₀))⁻¹ = 1 := by
      apply Subtype.ext
      change (u₀⁻¹ * u₀)⁻¹ = 1
      group
    change W.rho _ w = w
    rw [h1, W.rho.map_one, Module.End.one_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Exact fiber-trace formula for an induced bundle `Ind_{G_{x₀}}^G(W)`:
`fiberTrace(Ind W, a, x) = |G_{x₀}|⁻¹ ∑_{u ∈ G : u • x₀ = x ∧ u⁻¹ a u ∈ G_{x₀}} χ_W(u⁻¹ a u)`. -/
lemma indBundle_fiberTrace {G : Type} {X : Type*} [Group G] [Fintype G] [MulAction G X]
    [DecidableEq X] (x₀ : X) (W : ComplexRep ↥(MulAction.stabilizer G x₀)) (a : G) (x : X) :
    (indBundle x₀ W).fiberTrace a x =
      (Fintype.card ↥(MulAction.stabilizer G x₀) : ℂ)⁻¹ *
        ∑ u : G,
          if h : u • x₀ = x ∧ u⁻¹ * a * u ∈ MulAction.stabilizer G x₀ then
            W.character ⟨u⁻¹ * a * u, h.2⟩
          else 0 := by
  have hS0 : (Fintype.card ↥(MulAction.stabilizer G x₀) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold EquivBundle.fiberTrace
  by_cases hax : a • x = x
  · rw [dif_pos hax]
    by_cases horb : ∃ u₀ : G, u₀ • x₀ = x
    · rcases horb with ⟨u₀, hu₀⟩
      have hau₀ : u₀⁻¹ * a * u₀ ∈ MulAction.stabilizer G x₀ := by
        change (u₀⁻¹ * a * u₀) • x₀ = x₀
        rw [mul_smul, mul_smul, hu₀, hax, inv_smul_eq_iff, hu₀]
      let e := indBundleFiberEquiv x₀ W u₀ hu₀
      have hconj : e.toLinearMap.comp
          (((indBundle x₀ W).transport a x x hax).comp e.symm.toLinearMap) =
          W.rho ⟨u₀⁻¹ * a * u₀, hau₀⟩ := by
        ext w
        change (e.symm w).1 ⟨a⁻¹ * u₀, _⟩ = W.rho ⟨u₀⁻¹ * a * u₀, hau₀⟩ w
        change W.rho (⟨u₀⁻¹ * (a⁻¹ * u₀), _⟩ : ↥(MulAction.stabilizer G x₀))⁻¹ w = _
        congr 2
        apply Subtype.ext
        change (u₀⁻¹ * (a⁻¹ * u₀))⁻¹ = u₀⁻¹ * a * u₀
        group
      have htr : LinearMap.trace ℂ ((indBundle x₀ W).fiber x)
          ((indBundle x₀ W).transport a x x hax) = W.character ⟨u₀⁻¹ * a * u₀, hau₀⟩ := by
        rw [← LinearMap.trace_conj' _ e, LinearEquiv.conj_apply, LinearMap.comp_assoc, hconj]
        rfl
      rw [htr]
      -- Each `u` with `u • x₀ = x` is `u₀ * s` (`s ∈ G_{x₀}`), keeping the trace invariant.
      have hcond : ∀ u : G, (u • x₀ = x ∧ u⁻¹ * a * u ∈ MulAction.stabilizer G x₀) ↔
          u₀⁻¹ * u ∈ MulAction.stabilizer G x₀ := by
        intro u
        refine ⟨fun ⟨h1, _⟩ => ?_, fun hs => ?_⟩
        · change (u₀⁻¹ * u) • x₀ = x₀
          rw [mul_smul, h1, inv_smul_eq_iff, hu₀]
        · have hux : u • x₀ = x := by
            have hs' : (u₀⁻¹ * u) • x₀ = x₀ := hs
            rw [mul_smul, inv_smul_eq_iff, hu₀] at hs'
            exact hs'
          refine ⟨hux, ?_⟩
          change (u⁻¹ * a * u) • x₀ = x₀
          rw [mul_smul, mul_smul, hux, hax, inv_smul_eq_iff, hux]
      have hval : ∀ u : G, ∀ h : u • x₀ = x ∧ u⁻¹ * a * u ∈ MulAction.stabilizer G x₀,
          W.character ⟨u⁻¹ * a * u, h.2⟩ = W.character ⟨u₀⁻¹ * a * u₀, hau₀⟩ := by
        intro u h
        let s : ↥(MulAction.stabilizer G x₀) := ⟨u₀⁻¹ * u, (hcond u).mp h⟩
        have hconj_s : (⟨u⁻¹ * a * u, h.2⟩ : ↥(MulAction.stabilizer G x₀)) =
            s⁻¹ * ⟨u₀⁻¹ * a * u₀, hau₀⟩ * s := by
          apply Subtype.ext
          change u⁻¹ * a * u = (u₀⁻¹ * u)⁻¹ * (u₀⁻¹ * a * u₀) * (u₀⁻¹ * u)
          group
        rw [hconj_s]
        unfold ComplexRep.character
        rw [W.rho.map_mul, W.rho.map_mul]
        change LinearMap.trace ℂ W.space
          (((W.rho s⁻¹).comp (W.rho ⟨u₀⁻¹ * a * u₀, hau₀⟩)).comp (W.rho s)) = _
        rw [LinearMap.trace_comp_comm', ← LinearMap.comp_assoc]
        have hss : (W.rho s).comp (W.rho s⁻¹) = LinearMap.id := by
          change W.rho s * W.rho s⁻¹ = 1
          rw [← W.rho.map_mul, mul_inv_cancel, W.rho.map_one]
        rw [hss, LinearMap.id_comp]
      have hsum : (∑ u : G,
          if h : u • x₀ = x ∧ u⁻¹ * a * u ∈ MulAction.stabilizer G x₀ then
            W.character ⟨u⁻¹ * a * u, h.2⟩
          else 0) =
          (Fintype.card ↥(MulAction.stabilizer G x₀) : ℂ) *
            W.character ⟨u₀⁻¹ * a * u₀, hau₀⟩ := by
        classical
        have hrw : (∑ u : G,
            if h : u • x₀ = x ∧ u⁻¹ * a * u ∈ MulAction.stabilizer G x₀ then
              W.character ⟨u⁻¹ * a * u, h.2⟩
            else 0) =
            ∑ u ∈ Finset.univ.filter (fun u : G => u₀⁻¹ * u ∈ MulAction.stabilizer G x₀),
              W.character ⟨u₀⁻¹ * a * u₀, hau₀⟩ := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases h : u • x₀ = x ∧ u⁻¹ * a * u ∈ MulAction.stabilizer G x₀
          · rw [dif_pos h, if_pos ((hcond u).mp h), hval u h]
          · rw [dif_neg h, if_neg (mt (hcond u).mpr h)]
        rw [hrw, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hcard : (Finset.univ.filter
            (fun u : G => u₀⁻¹ * u ∈ MulAction.stabilizer G x₀)).card =
            Fintype.card ↥(MulAction.stabilizer G x₀) := by
          rw [← Finset.card_univ]
          refine Finset.card_bij (fun u hu => (⟨u₀⁻¹ * u, (Finset.mem_filter.mp hu).2⟩ :
              ↥(MulAction.stabilizer G x₀)))
            (fun _ _ => Finset.mem_univ _)
            (fun u₁ _ u₂ _ h => mul_left_cancel (congrArg Subtype.val h))
            (fun s _ => ⟨u₀ * s.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [inv_mul_cancel_left]; exact s.2⟩,
              Subtype.ext (inv_mul_cancel_left u₀ s.1)⟩)
        exact_mod_cast hcard
      rw [hsum, ← mul_assoc, inv_mul_cancel₀ hS0, one_mul]
    · have : IsEmpty {u : G // u • x₀ = x} := ⟨fun ⟨u, hu⟩ => horb ⟨u, hu⟩⟩
      have hsub : Subsingleton ((indBundle x₀ W).fiber x) :=
        ⟨fun f₁ f₂ => Subtype.ext (funext fun u => isEmptyElim u)⟩
      have htr0 : LinearMap.trace ℂ ((indBundle x₀ W).fiber x)
          ((indBundle x₀ W).transport a x x hax) = 0 := by
        have h0 : (indBundle x₀ W).transport a x x hax = 0 :=
          LinearMap.ext fun f => hsub.elim _ _
        rw [h0, map_zero]
      rw [htr0]
      symm
      rw [mul_eq_zero]
      refine Or.inr (Finset.sum_eq_zero fun u _ => dif_neg fun h => horb ⟨u, h.1⟩)
  · rw [dif_neg hax]
    symm
    rw [mul_eq_zero]
    refine Or.inr (Finset.sum_eq_zero fun u _ => dif_neg fun ⟨hux, hau⟩ => hax ?_)
    have hs : (u⁻¹ * a * u) • x₀ = x₀ := hau
    rw [mul_smul, mul_smul, hux, inv_smul_eq_iff, hux] at hs
    exact hs

/-- Irreducibility of `indBundle x₀ W` when `W` is an irreducible stabilizer representation. -/
lemma indBundle_isIrreducible {G : Type} {X : Type*} [Group G] [MulAction G X] (x₀ : X)
    {W : ComplexRep ↥(MulAction.stabilizer G x₀)} (hW : W.IsIrreducible) :
    (indBundle x₀ W).IsIrreducible := by
  let e₀ := indBundleFiberEquiv x₀ W 1 (one_smul G x₀)
  have : Nontrivial W.space := hW.1
  refine ⟨⟨x₀, e₀.toEquiv.nontrivial⟩, fun U hU => ?_⟩
  let U₀ : Submodule ℂ W.space := (U x₀).map e₀.toLinearMap
  have hU₀_inv : ∀ s : ↥(MulAction.stabilizer G x₀), ∀ w ∈ U₀, W.rho s w ∈ U₀ := by
    rintro s _ ⟨f, hf, rfl⟩
    refine ⟨(indBundle x₀ W).transport s.1 x₀ x₀ s.2 f, hU s.1 x₀ x₀ s.2 f hf, ?_⟩
    change f.1 ⟨s.1⁻¹ * 1, _⟩ = W.rho s (f.1 ⟨1, one_smul G x₀⟩)
    have hf2 := f.2 ⟨1, one_smul G x₀⟩ s⁻¹
    rw [inv_inv] at hf2
    convert hf2 using 2
    exact Subtype.ext (by simp)
  rcases hW.2 U₀ hU₀_inv with hbot | htop
  · refine Or.inl fun x => (Submodule.eq_bot_iff (U x)).mpr fun f hf => ?_
    refine Subtype.ext (funext fun ⟨u, hu⟩ => ?_)
    have hf₀ : (indBundle x₀ W).transport u⁻¹ x x₀ (inv_smul_eq_iff.mpr hu.symm) f ∈ U x₀ :=
      hU u⁻¹ x x₀ _ f hf
    have hw0 : e₀ ((indBundle x₀ W).transport u⁻¹ x x₀ (inv_smul_eq_iff.mpr hu.symm) f) = 0 :=
      (Submodule.mem_bot ℂ).mp (hbot ▸ ⟨_, hf₀, rfl⟩)
    have h1u : (u⁻¹)⁻¹ * (1 : G) = u := by group
    have hfeq : f.1 ⟨(u⁻¹)⁻¹ * 1, (mul_smul (u⁻¹)⁻¹ 1 x₀).trans
        ((congrArg ((u⁻¹)⁻¹ • ·) (one_smul G x₀)).trans (by rw [inv_inv]; exact hu))⟩ =
        f.1 ⟨u, hu⟩ := congrArg f.1 (Subtype.ext h1u)
    exact hfeq.symm.trans hw0
  · refine Or.inr fun x => Submodule.eq_top_iff'.mpr fun f => ?_
    by_cases horb : ∃ u : G, u • x₀ = x
    · rcases horb with ⟨u, hu⟩
      have hw : e₀ ((indBundle x₀ W).transport u⁻¹ x x₀ (inv_smul_eq_iff.mpr hu.symm) f) ∈ U₀ :=
        htop ▸ Submodule.mem_top
      rcases hw with ⟨f₀, hf₀, heq⟩
      have hf₀_eq : f₀ = (indBundle x₀ W).transport u⁻¹ x x₀ (inv_smul_eq_iff.mpr hu.symm) f :=
        e₀.injective heq
      have hfu : (indBundle x₀ W).transport u x₀ x hu f₀ ∈ U x := hU u x₀ x hu f₀ hf₀
      have hback : (indBundle x₀ W).transport u x₀ x hu f₀ = f := by
        rw [hf₀_eq, ← LinearMap.comp_apply, (indBundle x₀ W).transport_mul]
        have hcast : ∀ (k : G) (hk : k • x = x), k = 1 →
            (indBundle x₀ W).transport k x x hk f = f := by
          rintro _ _ rfl
          exact LinearMap.congr_fun ((indBundle x₀ W).transport_one x) f
        exact hcast (u * u⁻¹) _ (mul_inv_cancel u)
      rwa [hback] at hfu
    · have hf0 : f = 0 := Subtype.ext (funext fun ⟨u, hu⟩ => False.elim (horb ⟨u, hu⟩))
      rw [hf0]
      exact (U x).zero_mem

/-- Every irreducible `G`-equivariant vector bundle `V` on `X` is isomorphic to
`indBundle x₀ (V.stabRep x₀)` for any `x₀` with nontrivial fiber `V_{x₀}`, and `V.stabRep x₀`
is irreducible. -/
private lemma irred_bundle_equiv_indBundle {G : Type} {X : Type*} [Group G] [MulAction G X]
    {V : EquivBundle G X} (hV : V.IsIrreducible) (x₀ : X) (hnt : Nontrivial (V.fiber x₀)) :
    (V.stabRep x₀).IsIrreducible ∧
      Nonempty (EquivBundleEquiv V (indBundle x₀ (V.stabRep x₀))) := by
  classical
  let Uorb : ∀ x : X, Submodule ℂ (V.fiber x) := fun x =>
    if ∃ u : G, u • x₀ = x then ⊤ else ⊥
  have hUorb_sub : V.IsSubbundle Uorb := by
    intro g x y hxy v hv
    by_cases hx : ∃ u : G, u • x₀ = x
    · rcases hx with ⟨u, rfl⟩
      have hy : ∃ u' : G, u' • x₀ = y := ⟨g * u, (mul_smul g u x₀).trans hxy⟩
      simp [Uorb, hy]
    · simp only [Uorb, if_neg hx, Submodule.mem_bot] at hv
      rw [hv, map_zero]
      exact (Uorb y).zero_mem
  have hUorb_top : ∀ x : X, Uorb x = ⊤ := by
    rcases hV.2 Uorb hUorb_sub with hbot | htop
    · exfalso
      have h0 := hbot x₀
      have hex : ∃ u : G, u • x₀ = x₀ := ⟨1, one_smul G x₀⟩
      simp only [Uorb, if_pos hex] at h0
      exact top_ne_bot h0
    · exact htop
  -- Map `V` to `indBundle x₀ (V.stabRep x₀)`: `v ∈ V_x ↦ (u ↦ V.transport u⁻¹ x x₀ v)`.
  let toInd : ∀ x : X, V.fiber x →ₗ[ℂ] (indBundle x₀ (V.stabRep x₀)).fiber x := fun x =>
    { toFun := fun v =>
        ⟨fun u => V.transport u.1⁻¹ x x₀ (inv_smul_eq_iff.mpr u.2.symm) v,
          fun u s => by
            change V.transport (u.1 * s.1)⁻¹ x x₀ _ v =
              V.transport s.1⁻¹ x₀ x₀ _ (V.transport u.1⁻¹ x x₀ _ v)
            have hcast : ∀ (k : G) (hk : k • x = x₀), k = s.1⁻¹ * u.1⁻¹ →
                V.transport k x x₀ hk v =
                  V.transport s.1⁻¹ x₀ x₀ (inv_smul_eq_iff.mpr s.2.symm)
                    (V.transport u.1⁻¹ x x₀ (inv_smul_eq_iff.mpr u.2.symm) v) := by
              rintro _ _ rfl
              exact (LinearMap.congr_fun (V.transport_mul s.1⁻¹ u.1⁻¹ x x₀ x₀ _ _) v).symm
            exact hcast (u.1 * s.1)⁻¹ _ (mul_inv_rev u.1 s.1)⟩
      map_add' := fun v₁ v₂ => Subtype.ext (funext fun u => map_add _ v₁ v₂)
      map_smul' := fun c v => Subtype.ext (funext fun u => map_smul _ c v) }
  have hbij : ∀ x : X, Function.Bijective (toInd x) := by
    intro x
    by_cases horb : ∃ u : G, u • x₀ = x
    · rcases horb with ⟨u₀, hu₀⟩
      let e := indBundleFiberEquiv x₀ (V.stabRep x₀) u₀ hu₀
      refine ⟨fun v₁ v₂ heq => ?_, fun f => ?_⟩
      · have h0 : V.transport u₀⁻¹ x x₀ (inv_smul_eq_iff.mpr hu₀.symm) v₁ =
            V.transport u₀⁻¹ x x₀ (inv_smul_eq_iff.mpr hu₀.symm) v₂ :=
          congrArg e heq
        have hback : ∀ v : V.fiber x,
            V.transport u₀ x₀ x hu₀
              (V.transport u₀⁻¹ x x₀ (inv_smul_eq_iff.mpr hu₀.symm) v) = v := by
          intro v
          rw [← LinearMap.comp_apply, V.transport_mul]
          have hc : ∀ (k : G) (hk : k • x = x), k = 1 → V.transport k x x hk v = v := by
            rintro _ _ rfl; exact LinearMap.congr_fun (V.transport_one x) v
          exact hc (u₀ * u₀⁻¹) _ (mul_inv_cancel u₀)
        rw [← hback v₁, h0, hback v₂]
      · refine ⟨V.transport u₀ x₀ x hu₀ (e f), e.injective ?_⟩
        have hcomp := LinearMap.congr_fun
          (V.transport_mul u₀⁻¹ u₀ x₀ x x₀ hu₀ (inv_smul_eq_iff.mpr hu₀.symm)) (e f)
        have hcast : ∀ (k : G) (hk : k • x₀ = x₀), k = 1 →
            V.transport k x₀ x₀ hk (e f) = e f := by
          rintro _ _ rfl
          exact LinearMap.congr_fun (V.transport_one x₀) (e f)
        exact hcomp.trans (hcast (u₀⁻¹ * u₀) _ (inv_mul_cancel u₀))
    · have htop_x := hUorb_top x
      simp only [Uorb, if_neg horb] at htop_x
      have : Subsingleton (V.fiber x) :=
        ⟨fun v₁ v₂ => by
          have h1 : v₁ ∈ (⊥ : Submodule ℂ (V.fiber x)) := htop_x.symm ▸ Submodule.mem_top
          have h2 : v₂ ∈ (⊥ : Submodule ℂ (V.fiber x)) := htop_x.symm ▸ Submodule.mem_top
          rw [(Submodule.mem_bot ℂ).mp h1, (Submodule.mem_bot ℂ).mp h2]⟩
      have hsubI : Subsingleton ((indBundle x₀ (V.stabRep x₀)).fiber x) :=
        ⟨fun a b => Subtype.ext (funext fun ⟨u, hu⟩ => False.elim (horb ⟨u, hu⟩))⟩
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun f => ⟨0, hsubI.elim _ f⟩⟩
  have heqv : EquivBundleEquiv V (indBundle x₀ (V.stabRep x₀)) :=
    { app := fun x => LinearEquiv.ofBijective (toInd x) (hbij x)
      comm := fun g x y hxy v => by
        apply Subtype.ext
        funext ⟨u, hu⟩
        change V.transport u⁻¹ y x₀ _ (V.transport g x y hxy v) =
          V.transport (g⁻¹ * u)⁻¹ x x₀ _ v
        rw [← LinearMap.comp_apply, V.transport_mul]
        have hcast : ∀ (k : G) (hk : k • x = x₀), k = (g⁻¹ * u)⁻¹ →
            V.transport k x x₀ hk v =
              V.transport (g⁻¹ * u)⁻¹ x x₀
                (inv_smul_eq_iff.mpr ((mul_smul g⁻¹ u x₀).trans
                  ((congrArg (g⁻¹ • ·) hu).trans (inv_smul_eq_iff.mpr hxy.symm))).symm) v := by
          rintro _ _ rfl; rfl
        exact hcast (u⁻¹ * g) _ (by group) }
  -- Show `V.stabRep x₀` is irreducible.
  refine ⟨⟨hnt, fun W₀ hW₀ => ?_⟩, ⟨heqv⟩⟩
  let UW : ∀ x : X, Submodule ℂ (V.fiber x) := fun x =>
    { carrier := {v | ∀ u : G, ∀ hu : u • x₀ = x,
        V.transport u⁻¹ x x₀ (inv_smul_eq_iff.mpr hu.symm) v ∈ W₀}
      zero_mem' := fun _ _ => by rw [map_zero]; exact W₀.zero_mem
      add_mem' := fun {a b} ha hb u hu => by rw [map_add]; exact W₀.add_mem (ha u hu) (hb u hu)
      smul_mem' := fun c {a} ha u hu => by rw [map_smul]; exact W₀.smul_mem c (ha u hu) }
  have hUW_sub : V.IsSubbundle UW := by
    intro g x y hxy v hv u hu
    have hgu : (g⁻¹ * u) • x₀ = x := by
      rw [mul_smul, hu, inv_smul_eq_iff, hxy]
    have h1 := hv (g⁻¹ * u) hgu
    have heq : V.transport u⁻¹ y x₀ (inv_smul_eq_iff.mpr hu.symm) (V.transport g x y hxy v) =
        V.transport (g⁻¹ * u)⁻¹ x x₀ (inv_smul_eq_iff.mpr hgu.symm) v := by
      rw [← LinearMap.comp_apply, V.transport_mul]
      have hc : ∀ (k : G) (hk : k • x = x₀), k = (g⁻¹ * u)⁻¹ →
          V.transport k x x₀ hk v =
            V.transport (g⁻¹ * u)⁻¹ x x₀ (inv_smul_eq_iff.mpr hgu.symm) v := by
        rintro _ _ rfl; rfl
      exact hc (u⁻¹ * g) _ (by group)
    rwa [heq]
  have hUWx₀ : UW x₀ = W₀ := by
    ext v
    refine ⟨fun hv => ?_, fun hv u hu => ?_⟩
    · have h1 := hv 1 (one_smul G x₀)
      have h1' : (1 : G)⁻¹ = 1 := inv_one
      revert h1
      generalize (inv_smul_eq_iff.mpr (one_smul G x₀).symm : (1 : G)⁻¹ • x₀ = x₀) = hp
      revert hp
      rw [h1']
      intro _ h1
      rwa [V.transport_one x₀, LinearMap.id_apply] at h1
    · exact hW₀ ⟨u⁻¹, inv_smul_eq_iff.mpr hu.symm⟩ v hv
  rcases hV.2 UW hUW_sub with hbot | htop
  · exact Or.inl (hUWx₀ ▸ hbot x₀)
  · exact Or.inr (hUWx₀ ▸ htop x₀)

/-- Explicit bijection between `IrredBundleClass G X` and orbit-stabilizer pairs
`(ω ∈ G \ X, σ ∈ Irr(G_{x_ω}))`. -/
private noncomputable def orbitIrredToBundle {G : Type} {X : Type*} [Group G] [MulAction G X]
    (p : Σ ω : MulAction.orbitRel.Quotient G X, IrredRep ↥(MulAction.stabilizer G ω.out)) :
    IrredBundleClass G X :=
  Quotient.mk (irredBundleSetoid G X)
    ⟨indBundle p.1.out p.2.rep, indBundle_isIrreducible p.1.out (Quotient.out p.2).2⟩

private lemma orbitIrredToBundle_bijective {G : Type} {X : Type*} [Group G] [MulAction G X] :
    Function.Bijective (orbitIrredToBundle (G := G) (X := X)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨ω₁, σ₁⟩ ⟨ω₂, σ₂⟩ heq
    rcases Quotient.exact heq with ⟨e⟩
    -- Compare orbits: `(indBundle ω₁.out σ₁.rep)` has nontrivial fiber at `ω₁.out`.
    have hnt₁ : Nontrivial ((indBundle ω₁.out σ₁.rep).fiber ω₁.out) := by
      have : Nontrivial σ₁.rep.space := (Quotient.out σ₁).2.1
      exact (indBundleFiberEquiv ω₁.out σ₁.rep 1 (one_smul G ω₁.out)).toEquiv.nontrivial
    have hnt₂ : Nontrivial ((indBundle ω₂.out σ₂.rep).fiber ω₁.out) :=
      (e.app ω₁.out).symm.toEquiv.nontrivial
    have horb : ∃ u : G, u • ω₂.out = ω₁.out := by
      by_contra hno
      have hsub2 : Subsingleton ((indBundle ω₂.out σ₂.rep).fiber ω₁.out) :=
        ⟨fun a b => Subtype.ext (funext fun ⟨u, hu⟩ => False.elim (hno ⟨u, hu⟩))⟩
      exact @not_subsingleton _ hnt₂ hsub2
    have hω : ω₁ = ω₂ := by
      rcases horb with ⟨u, hu⟩
      have h1 : Quotient.mk (MulAction.orbitRel G X) ω₁.out = ω₁ := Quotient.out_eq ω₁
      have h2 : Quotient.mk (MulAction.orbitRel G X) ω₂.out = ω₂ := Quotient.out_eq ω₂
      rw [← h1, ← h2]
      exact Quotient.sound ⟨u, hu⟩
    subst hω
    refine Sigma.ext rfl (heq_of_eq ?_)
    -- Now restrict `e` to fiber `ω₁.out` to get `σ₁.rep ≅ σ₂.rep`.
    let e₁ := indBundleFiberEquiv ω₁.out σ₁.rep 1 (one_smul G ω₁.out)
    let e₂ := indBundleFiberEquiv ω₁.out σ₂.rep 1 (one_smul G ω₁.out)
    have hcomm : ∀ (i : Bool) (σ : IrredRep ↥(MulAction.stabilizer G ω₁.out))
        (s : ↥(MulAction.stabilizer G ω₁.out)) (f : (indBundle ω₁.out σ.rep).fiber ω₁.out),
        indBundleFiberEquiv ω₁.out σ.rep 1 (one_smul G ω₁.out)
          ((indBundle ω₁.out σ.rep).transport s.1 ω₁.out ω₁.out s.2 f) =
          σ.rep.rho s (indBundleFiberEquiv ω₁.out σ.rep 1 (one_smul G ω₁.out) f) := by
      intro _ σ s f
      change f.1 ⟨s.1⁻¹ * 1, _⟩ = σ.rep.rho s (f.1 ⟨1, one_smul G ω₁.out⟩)
      have hf := f.2 ⟨1, one_smul G ω₁.out⟩ s⁻¹
      rw [inv_inv] at hf
      convert hf using 2
      exact Subtype.ext (by simp)
    have hiso : ComplexRepEquiv σ₁.rep σ₂.rep :=
      { toLinearEquiv := (e₁.symm.trans (e.app ω₁.out)).trans e₂
        map_rho := fun s w => by
          simp only [LinearEquiv.trans_apply]
          have h1 := hcomm true σ₁ s (e₁.symm w)
          rw [e₁.apply_symm_apply] at h1
          have h1' : e₁.symm (σ₁.rep.rho s w) =
              (indBundle ω₁.out σ₁.rep).transport s.1 ω₁.out ω₁.out s.2 (e₁.symm w) :=
            e₁.injective ((e₁.apply_symm_apply _).trans h1.symm)
          rw [h1', e.comm s.1 ω₁.out ω₁.out s.2, hcomm false σ₂ s] }
    have hmk1 : Quotient.mk (irredRepSetoid _) ⟨σ₁.rep, (Quotient.out σ₁).2⟩ = σ₁ :=
      Quotient.out_eq σ₁
    have hmk2 : Quotient.mk (irredRepSetoid _) ⟨σ₂.rep, (Quotient.out σ₂).2⟩ = σ₂ :=
      Quotient.out_eq σ₂
    rw [← hmk1, ← hmk2]
    exact Quotient.sound ⟨hiso⟩
  · intro b
    refine Quotient.inductionOn b fun B => ?_
    rcases B.2.1 with ⟨x, hntx⟩
    let ω : MulAction.orbitRel.Quotient G X := Quotient.mk (MulAction.orbitRel G X) x
    have hrel : MulAction.orbitRel G X ω.out x :=
      Quotient.exact (Quotient.out_eq ω)
    rcases hrel with ⟨u, hu⟩
    -- `u • x = ω.out`, so fiber `B.1.fiber ω.out` is also nontrivial.
    have hntω : Nontrivial (B.1.fiber ω.out) := by
      let eqv : B.1.fiber x ≃ₗ[ℂ] B.1.fiber ω.out :=
        { toFun := B.1.transport u x ω.out hu
          invFun := B.1.transport u⁻¹ ω.out x (inv_smul_eq_iff.mpr hu.symm)
          left_inv := fun v => by
            rw [← LinearMap.comp_apply, B.1.transport_mul]
            have hc : ∀ (k : G) (hk : k • x = x), k = 1 → B.1.transport k x x hk v = v := by
              rintro _ _ rfl; exact LinearMap.congr_fun (B.1.transport_one x) v
            exact hc (u⁻¹ * u) _ (inv_mul_cancel u)
          right_inv := fun v => by
            rw [← LinearMap.comp_apply, B.1.transport_mul]
            have hc : ∀ (k : G) (hk : k • ω.out = ω.out), k = 1 →
                B.1.transport k ω.out ω.out hk v = v := by
              rintro _ _ rfl; exact LinearMap.congr_fun (B.1.transport_one ω.out) v
            exact hc (u * u⁻¹) _ (mul_inv_cancel u)
          map_add' := map_add _
          map_smul' := map_smul _ }
      exact eqv.symm.nontrivial
    rcases irred_bundle_equiv_indBundle B.2 ω.out hntω with ⟨hirr, ⟨eB⟩⟩
    let σ : IrredRep ↥(MulAction.stabilizer G ω.out) :=
      Quotient.mk (irredRepSetoid _) ⟨B.1.stabRep ω.out, hirr⟩
    rcases Quotient.exact (Quotient.out_eq σ) with ⟨eσ⟩
    -- Transport `eσ : σ.rep ≃ B.1.stabRep ω.out` through `indBundle ω.out`.
    have eind : EquivBundleEquiv (indBundle ω.out σ.rep) (indBundle ω.out (B.1.stabRep ω.out)) :=
      { app := fun y =>
          { toFun := fun f =>
              ⟨fun v => eσ.toLinearEquiv (f.1 v), fun v s => by
                dsimp only
                rw [f.2 v s]
                exact eσ.map_rho s⁻¹ (f.1 v)⟩
            invFun := fun f =>
              ⟨fun v => eσ.toLinearEquiv.symm (f.1 v), fun v s => by
                dsimp only
                rw [f.2 v s]
                exact eσ.symm.map_rho s⁻¹ (f.1 v)⟩
            left_inv := fun f => Subtype.ext (funext fun v => eσ.toLinearEquiv.symm_apply_apply _)
            right_inv := fun f => Subtype.ext (funext fun v => eσ.toLinearEquiv.apply_symm_apply _)
            map_add' := fun _ _ => Subtype.ext (funext fun _ => map_add _ _ _)
            map_smul' := fun _ _ => Subtype.ext (funext fun _ => map_smul _ _ _) }
        comm := fun _ _ _ _ _ => rfl }
    exact ⟨⟨ω, σ⟩, Quotient.sound ⟨eind.trans eB.symm⟩⟩

/-- For a finite group `G` and finite `G`-set `X`, `IrredBundleClass G X` is finite. -/
theorem irredBundleClass_finite (G : Type) (X : Type*) [Group G] [Finite G] [Finite X]
    [MulAction G X] : Finite (IrredBundleClass G X) := by
  classical
  exact Finite.of_surjective (orbitIrredToBundle (G := G) (X := X))
    orbitIrredToBundle_bijective.2

noncomputable instance irredBundleClassFintype (G : Type) (X : Type*) [Group G] [Finite G]
    [Finite X] [MulAction G X] : Fintype (IrredBundleClass G X) :=
  @Fintype.ofFinite (IrredBundleClass G X) (irredBundleClass_finite G X)

/-- Dimension of `Hom_G(V, W)` for equivariant bundles equals
`|G|⁻¹ ∑_{g ∈ G} ∑_{x ∈ X} fiberTrace(W, g, x) * fiberTrace(V, g⁻¹, x)`. -/
lemma finrank_bundleHomSubmodule {G X : Type} [Group G] [Fintype G] [Fintype X]
    [MulAction G X] [DecidableEq X] (V W : EquivBundle G X) :
    (Module.finrank ℂ ↥(bundleHomSubmodule V W) : ℂ) =
      (Fintype.card G : ℂ)⁻¹ *
        ∑ g : G, ∑ x : X, W.fiberTrace g x * V.fiberTrace g⁻¹ x := by
  let homRep : ComplexRep G :=
    { space := ∀ x : X, V.fiber x →ₗ[ℂ] W.fiber x
      instAddCommGroup := inferInstance
      instModule := inferInstance
      instFinite := inferInstance
      rho :=
        { toFun := fun g =>
            { toFun := fun f x =>
                (W.transport g (g⁻¹ • x) x (smul_inv_smul g x)).comp
                  ((f (g⁻¹ • x)).comp (V.transport g⁻¹ x (g⁻¹ • x) rfl))
              map_add' := fun f₁ f₂ => by ext x v; simp
              map_smul' := fun c f => by ext x v; simp }
          map_one' := by
            apply LinearMap.ext; intro f; funext x; apply LinearMap.ext; intro v
            have h1 : (1 : G)⁻¹ = 1 := inv_one
            have h1x : (1 : G)⁻¹ • x = x := by simp
            change W.transport 1 ((1 : G)⁻¹ • x) x _
              (f ((1 : G)⁻¹ • x) (V.transport (1 : G)⁻¹ x ((1 : G)⁻¹ • x) rfl v)) = f x v
            have : ∀ (g₀ : G) (hg₀ : g₀ = 1) (y : X) (hy : g₀ • x = y) (hy1 : (1 : G) • y = x),
                W.transport 1 y x hy1 (f y (V.transport g₀ x y hy v)) = f x v := by
              intro g₀ hg₀ y hy hy1
              subst hg₀
              have hxy : y = x := hy.symm.trans (one_smul G x)
              subst hxy
              rw [V.transport_one, W.transport_one]
              rfl
            exact this (1 : G)⁻¹ h1 ((1 : G)⁻¹ • x) rfl (smul_inv_smul (1 : G) x)
          map_mul' := fun g₁ g₂ => by
            apply LinearMap.ext; intro f; funext x; apply LinearMap.ext; intro v
            change W.transport (g₁ * g₂) ((g₁ * g₂)⁻¹ • x) x _
                (f ((g₁ * g₂)⁻¹ • x)
                  (V.transport (g₁ * g₂)⁻¹ x ((g₁ * g₂)⁻¹ • x) rfl v)) =
              W.transport g₁ (g₁⁻¹ • x) x _
                (W.transport g₂ (g₂⁻¹ • (g₁⁻¹ • x)) (g₁⁻¹ • x) _
                  (f (g₂⁻¹ • (g₁⁻¹ • x))
                    (V.transport g₂⁻¹ (g₁⁻¹ • x) (g₂⁻¹ • (g₁⁻¹ • x)) rfl
                      (V.transport g₁⁻¹ x (g₁⁻¹ • x) rfl v))))
            have hV : V.transport g₂⁻¹ (g₁⁻¹ • x) (g₂⁻¹ • (g₁⁻¹ • x)) rfl
                (V.transport g₁⁻¹ x (g₁⁻¹ • x) rfl v) =
              V.transport (g₂⁻¹ * g₁⁻¹) x (g₂⁻¹ • (g₁⁻¹ • x)) (mul_smul g₂⁻¹ g₁⁻¹ x) v :=
              LinearMap.congr_fun (V.transport_mul g₂⁻¹ g₁⁻¹ x _ _ rfl rfl) v
            rw [hV, ← LinearMap.comp_apply (W.transport g₁ _ _ _), W.transport_mul]
            have hinv : g₂⁻¹ * g₁⁻¹ = (g₁ * g₂)⁻¹ := (mul_inv_rev g₁ g₂).symm
            have hpt : g₂⁻¹ • (g₁⁻¹ • x) = (g₁ * g₂)⁻¹ • x := by
              rw [← mul_smul, hinv]
            have : ∀ (y : X) (hy : (g₁ * g₂)⁻¹ • x = y) (hy2 : (g₁ * g₂) • y = x)
                (hinv' : (g₁ * g₂)⁻¹ • x = y),
                W.transport (g₁ * g₂) ((g₁ * g₂)⁻¹ • x) x (smul_inv_smul (g₁ * g₂) x)
                  (f ((g₁ * g₂)⁻¹ • x)
                    (V.transport (g₁ * g₂)⁻¹ x ((g₁ * g₂)⁻¹ • x) rfl v)) =
                W.transport (g₁ * g₂) y x hy2
                  (f y (V.transport (g₁ * g₂)⁻¹ x y hinv' v)) := by
              intro y hy _ _
              subst hy
              rfl
            revert hpt
            generalize (mul_smul g₂⁻¹ g₁⁻¹ x) = hpV
            revert hpV
            rw [hinv]
            intro hpV hpt
            exact this _ hpt.symm _ hpV } }
  have heq : bundleHomSubmodule V W = fixedSubmodule homRep := by
    ext f
    constructor
    · intro hf g
      funext x; apply LinearMap.ext; intro v
      change W.transport g (g⁻¹ • x) x _ (f (g⁻¹ • x) (V.transport g⁻¹ x (g⁻¹ • x) rfl v)) =
        f x v
      rw [← LinearMap.comp_apply (W.transport g _ _ _), ← hf g (g⁻¹ • x) x (smul_inv_smul g x),
        LinearMap.comp_apply, ← LinearMap.comp_apply (V.transport g _ _ _), V.transport_mul]
      have hc : ∀ (k : G) (hk : k • x = x), k = 1 → f x (V.transport k x x hk v) = f x v := by
        rintro _ _ rfl; rw [V.transport_one, LinearMap.id_apply]
      exact hc (g * g⁻¹) _ (mul_inv_cancel g)
    · intro hf g x y hxy
      subst hxy
      ext v
      have hfg := congrFun (congrArg (fun k => k (g • x)) (hf g)) (V.transport g x (g • x) rfl v)
      change W.transport g (g⁻¹ • (g • x)) (g • x) _
        (f (g⁻¹ • (g • x))
          (V.transport g⁻¹ (g • x) (g⁻¹ • (g • x)) rfl (V.transport g x (g • x) rfl v))) =
        f (g • x) (V.transport g x (g • x) rfl v) at hfg
      change f (g • x) (V.transport g x (g • x) rfl v) =
        W.transport g x (g • x) rfl (f x v)
      rw [← hfg]
      have hgx : g⁻¹ • (g • x) = x := inv_smul_smul g x
      have hstep : ∀ (z : X) (hz : g⁻¹ • (g • x) = z) (hz2 : g • z = g • x),
          W.transport g z (g • x) hz2
            (f z (V.transport g⁻¹ (g • x) z hz (V.transport g x (g • x) rfl v))) =
          W.transport g x (g • x) rfl (f x v) := by
        intro z hz hz2
        have hxz : x = z := (inv_smul_smul g x).symm.trans hz
        cases hxz
        congr 2
        rw [← LinearMap.comp_apply, V.transport_mul]
        have hc : ∀ (k : G) (hk : k • x = x), k = 1 → V.transport k x x hk v = v := by
          rintro _ _ rfl; exact LinearMap.congr_fun (V.transport_one x) v
        exact hc (g⁻¹ * g) _ (inv_mul_cancel g)
      exact hstep (g⁻¹ • (g • x)) rfl (smul_inv_smul g (g • x))
  rw [heq, finrank_fixedSubmodule homRep]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  -- Decompose `homRep.rho g` over fibers `x : X`: off-diagonal blocks (`g • x ≠ x`) contribute `0`.
  change LinearMap.trace ℂ (∀ x : X, V.fiber x →ₗ[ℂ] W.fiber x) (homRep.rho g) = _
  have hdecomp : homRep.rho g = ∑ x : X,
      (LinearMap.single ℂ (fun y : X => V.fiber y →ₗ[ℂ] W.fiber y) x).comp
        (({ toFun := fun f : V.fiber (g⁻¹ • x) →ₗ[ℂ] W.fiber (g⁻¹ • x) =>
              (W.transport g (g⁻¹ • x) x (smul_inv_smul g x)).comp
                (f.comp (V.transport g⁻¹ x (g⁻¹ • x) rfl))
            map_add' := fun _ _ => by ext v; simp
            map_smul' := fun _ _ => by ext v; simp } :
            (V.fiber (g⁻¹ • x) →ₗ[ℂ] W.fiber (g⁻¹ • x)) →ₗ[ℂ]
              (V.fiber x →ₗ[ℂ] W.fiber x)).comp
          (LinearMap.proj (g⁻¹ • x))) := by
    apply LinearMap.ext; intro f; funext y; apply LinearMap.ext; intro v
    simp only [LinearMap.sum_apply, LinearMap.coe_comp, Function.comp_apply, Finset.sum_apply]
    rw [Finset.sum_eq_single y]
    · simp only [LinearMap.single_apply, Pi.single_eq_same]; rfl
    · intro x _ hxy
      rw [LinearMap.single_apply, Pi.single_eq_of_ne hxy.symm, LinearMap.zero_apply]
    · intro h
      exact False.elim (h (Finset.mem_univ y))
  rw [hdecomp, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc]
  by_cases hgx : g • x = x
  · have hginv : g⁻¹ • x = x := inv_smul_eq_iff.mpr hgx.symm
    have hterm : ∀ (y : X) (hy : g⁻¹ • x = y) (hy2 : g • y = x),
        LinearMap.trace ℂ (V.fiber x →ₗ[ℂ] W.fiber x)
          (({ toFun := fun f : V.fiber y →ₗ[ℂ] W.fiber y =>
                (W.transport g y x hy2).comp (f.comp (V.transport g⁻¹ x y hy))
              map_add' := fun _ _ => by ext v; simp
              map_smul' := fun _ _ => by ext v; simp } :
              (V.fiber y →ₗ[ℂ] W.fiber y) →ₗ[ℂ] (V.fiber x →ₗ[ℂ] W.fiber x)).comp
            ((LinearMap.proj y).comp
              (LinearMap.single ℂ (fun z : X => V.fiber z →ₗ[ℂ] W.fiber z) x))) =
          W.fiberTrace g x * V.fiberTrace g⁻¹ x := by
      intro y hy hy2
      have hxy : x = y := hginv.symm.trans hy
      subst hxy
      have hps : (LinearMap.proj x).comp
          (LinearMap.single ℂ (fun z : X => V.fiber z →ₗ[ℂ] W.fiber z) x) = LinearMap.id := by
        ext f; simp
      rw [hps, LinearMap.comp_id, trace_prePostComp, mul_comm]
      simp only [EquivBundle.fiberTrace, dif_pos hy2, dif_pos hy]
    exact hterm (g⁻¹ • x) rfl (smul_inv_smul g x)
  · have hne : x ≠ g⁻¹ • x := fun h => hgx ((inv_smul_eq_iff.mp h.symm).symm)
    have hps : (LinearMap.proj (g⁻¹ • x)).comp
        (LinearMap.single ℂ (fun z : X => V.fiber z →ₗ[ℂ] W.fiber z) x) = 0 := by
      ext f
      rw [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply,
        Pi.single_eq_of_ne hne.symm, LinearMap.zero_apply]; rfl
    rw [hps, LinearMap.comp_zero, map_zero]
    simp only [EquivBundle.fiberTrace, dif_neg hgx, zero_mul]

/-- Schur's lemma for irreducible equivariant vector bundles over `ℂ`. -/
lemma finrank_bundleHom_irred {G X : Type*} [Group G] [MulAction G X]
    {B₁ B₂ : EquivBundle G X} (h₁ : B₁.IsIrreducible) (h₂ : B₂.IsIrreducible)
    [Decidable (Nonempty (EquivBundleEquiv B₁ B₂))] :
    Module.finrank ℂ ↥(bundleHomSubmodule B₁ B₂) =
      if Nonempty (EquivBundleEquiv B₁ B₂) then 1 else 0 := by
  by_cases hiso : Nonempty (EquivBundleEquiv B₁ B₂)
  · rw [if_pos hiso]
    rcases hiso with ⟨e⟩
    have he_mem : (fun x => (e.app x).toLinearMap) ∈ bundleHomSubmodule B₁ B₂ :=
      fun g x y h => LinearMap.ext fun v => e.comm g x y h v
    rcases h₁.1 with ⟨x₀, hnt₀⟩
    have hscalar : ∀ f ∈ bundleHomSubmodule B₁ B₁,
        ∃ c : ℂ, f = c • (fun x => (LinearMap.id : B₁.fiber x →ₗ[ℂ] B₁.fiber x)) := by
      intro f hf
      have : Nontrivial (B₁.fiber x₀) := hnt₀
      rcases Module.End.exists_eigenvalue (f x₀) with ⟨c, hc⟩
      let K : ∀ x : X, Submodule ℂ (B₁.fiber x) := fun x =>
        LinearMap.ker (f x - c • LinearMap.id)
      have hKsub : B₁.IsSubbundle K := by
        intro g x y h v hv
        simp only [K, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
          LinearMap.id_apply] at hv ⊢
        rw [← LinearMap.comp_apply, hf g x y h, LinearMap.comp_apply, ← map_smul, ← map_sub,
          hv, map_zero]
      rcases h₁.2 K hKsub with hbot | htop
      · exfalso
        rcases hc.exists_hasEigenvector with ⟨v₀, hv₀⟩
        apply hv₀.2
        have hm : v₀ ∈ K x₀ := by
          simp only [K, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
            LinearMap.id_apply, hv₀.apply_eq_smul, sub_self]
        exact (Submodule.mem_bot ℂ).mp (hbot x₀ ▸ hm)
      · refine ⟨c, funext fun x => LinearMap.ext fun v => ?_⟩
        have hv : v ∈ K x := htop x ▸ Submodule.mem_top
        exact sub_eq_zero.mp hv
    let spanMap : ℂ →ₗ[ℂ] ↥(bundleHomSubmodule B₁ B₂) :=
      { toFun := fun c => c • ⟨fun x => (e.app x).toLinearMap, he_mem⟩
        map_add' := fun a b => add_smul a b _
        map_smul' := fun a b => by
          change (a * b) • _ = a • b • _
          exact mul_smul a b _ }
    have hbij : Function.Bijective spanMap := by
      refine ⟨fun c₁ c₂ h => ?_, fun ⟨f, hf⟩ => ?_⟩
      · have : Nontrivial (B₁.fiber x₀) := hnt₀
        rcases exists_ne (0 : B₁.fiber x₀) with ⟨v, hv⟩
        have hv1 := LinearMap.congr_fun (congrFun (congrArg Subtype.val h) x₀) v
        change c₁ • e.app x₀ v = c₂ • e.app x₀ v at hv1
        have hsub : (c₁ - c₂) • e.app x₀ v = 0 := by rw [sub_smul, hv1, sub_self]
        have hev : e.app x₀ v ≠ 0 := fun h0 =>
          hv ((e.app x₀).injective (h0.trans (map_zero _).symm))
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hev)
      · have hcomp : (fun x => (e.app x).symm.toLinearMap.comp (f x)) ∈
            bundleHomSubmodule B₁ B₁ := fun g x y h =>
          LinearMap.ext fun v => by
            have hfv : f y (B₁.transport g x y h v) = B₂.transport g x y h (f x v) :=
              LinearMap.congr_fun (hf g x y h) v
            change (e.symm.app y) (f y (B₁.transport g x y h v)) =
              B₁.transport g x y h ((e.symm.app x) (f x v))
            rw [hfv]
            exact e.symm.comm g x y h (f x v)
        rcases hscalar _ hcomp with ⟨c, hc⟩
        refine ⟨c, Subtype.ext (funext fun x => LinearMap.ext fun v => ?_)⟩
        have hcv := congrArg (e.app x) (LinearMap.congr_fun (congrFun hc x) v)
        change c • e.app x v = f x v
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
          (e.app x).apply_symm_apply, Pi.smul_apply, LinearMap.smul_apply, LinearMap.id_apply,
          map_smul] at hcv
        exact hcv.symm
    exact (LinearEquiv.ofBijective spanMap hbij).symm.finrank_eq.trans (Module.finrank_self ℂ)
  · rw [if_neg hiso]
    have : Subsingleton ↥(bundleHomSubmodule B₁ B₂) := by
      refine Subsingleton.intro fun ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ => Subtype.ext (sub_eq_zero.mp ?_)
      let d := f₁ - f₂
      have hd : d ∈ bundleHomSubmodule B₁ B₂ := (bundleHomSubmodule B₁ B₂).sub_mem hf₁ hf₂
      by_contra hne
      have hker_sub : B₁.IsSubbundle (fun x => LinearMap.ker (d x)) := by
        intro g x y h v hv
        simp only [LinearMap.mem_ker] at hv ⊢
        rw [← LinearMap.comp_apply, hd g x y h, LinearMap.comp_apply, hv, map_zero]
      have hran_sub : B₂.IsSubbundle (fun x => LinearMap.range (d x)) := by
        rintro g x y h _ ⟨v, rfl⟩
        exact ⟨B₁.transport g x y h v, LinearMap.congr_fun (hd g x y h) v⟩
      have hker : ∀ x, LinearMap.ker (d x) = ⊥ := by
        rcases h₁.2 _ hker_sub with h | h
        · exact h
        · exfalso; refine hne (funext fun x => LinearMap.ext fun v => ?_)
          exact LinearMap.mem_ker.mp (h x ▸ Submodule.mem_top)
      have hran : ∀ x, LinearMap.range (d x) = ⊤ := by
        rcases h₂.2 _ hran_sub with h | h
        · exfalso; refine hne (funext fun x => LinearMap.ext fun v => ?_)
          have hmem : d x v ∈ LinearMap.range (d x) := ⟨v, rfl⟩
          rw [h x] at hmem
          exact (Submodule.mem_bot ℂ).mp hmem
        · exact h
      exact hiso ⟨{
        app := fun x => LinearEquiv.ofBijective (d x)
          ⟨LinearMap.ker_eq_bot.mp (hker x), LinearMap.range_eq_top.mp (hran x)⟩
        comm := fun g x y h v => LinearMap.congr_fun (hd g x y h) v }⟩
    exact Module.finrank_zero_of_subsingleton

/-- Finite indexed direct sum of `G`-equivariant vector bundles on `X`. -/
def piBundle {G X : Type*} [Group G] [MulAction G X] {ι : Type} [Fintype ι]
    (F : ι → EquivBundle G X) : EquivBundle G X where
  fiber x := ∀ i : ι, (F i).fiber x
  instAddCommGroup _ := inferInstance
  instModule _ := inferInstance
  instFinite _ := inferInstance
  transport g x y h :=
    { toFun := fun f i => (F i).transport g x y h (f i)
      map_add' := fun a b => funext fun i => map_add ((F i).transport g x y h) (a i) (b i)
      map_smul' := fun c f => funext fun i => map_smul ((F i).transport g x y h) c (f i) }
  transport_one x := LinearMap.ext fun f => funext fun i =>
    LinearMap.congr_fun ((F i).transport_one x) (f i)
  transport_mul g₁ g₂ x y z h₂ h₁ := LinearMap.ext fun f => funext fun i =>
    LinearMap.congr_fun ((F i).transport_mul g₁ g₂ x y z h₂ h₁) (f i)

/-- Complete reducibility of equivariant vector bundles over a finite group `G` on a finite `G`-set
`X`, and decomposition into `IrredBundleClass G X` with exact multiplicities. -/
lemma bundle_exists_irred_decomp {G X : Type} [Group G] [Finite G] [Finite X]
    [MulAction G X] (V : EquivBundle G X) :
    ∃ (k : ℕ) (S : Fin k → {B : EquivBundle G X // B.IsIrreducible}),
      Nonempty (EquivBundleEquiv V (piBundle fun i => (S i).1)) := by
  let _ : Fintype X := Fintype.ofFinite X
  suffices h : ∀ n : ℕ, ∀ W : EquivBundle G X, (∑ x : X, Module.finrank ℂ (W.fiber x)) = n →
      ∃ (k : ℕ) (S : Fin k → {B : EquivBundle G X // B.IsIrreducible}),
        Nonempty (EquivBundleEquiv W (piBundle fun i => (S i).1)) from
    h _ V rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W hWn
    by_cases h0 : n = 0
    · subst h0
      have hsub : ∀ x : X, Subsingleton (W.fiber x) := fun x =>
        Module.finrank_zero_iff.mp
          (Nat.eq_zero_of_le_zero
            ((Finset.single_le_sum (fun y _ => Nat.zero_le _) (Finset.mem_univ x)).trans hWn.le))
      let S₀ : Fin 0 → {B : EquivBundle G X // B.IsIrreducible} := fun i => Fin.elim0 i
      let app0 : ∀ x : X, W.fiber x ≃ₗ[ℂ] ∀ i : Fin 0, (S₀ i).1.fiber x := fun x =>
        { toFun := fun _ i => Fin.elim0 i
          invFun := fun _ => 0
          left_inv := fun _ => (hsub x).elim _ _
          right_inv := fun _ => funext fun i => Fin.elim0 i
          map_add' := fun _ _ => funext fun i => Fin.elim0 i
          map_smul' := fun _ _ => funext fun i => Fin.elim0 i }
      exact ⟨0, S₀, ⟨{ app := app0, comm := fun _ _ _ _ _ => funext fun i => Fin.elim0 i }⟩⟩
    · have hex_nt : ∃ x : X, Nontrivial (W.fiber x) := by
        by_contra hno
        apply h0
        rw [← hWn]
        refine Finset.sum_eq_zero fun x _ => ?_
        have : Subsingleton (W.fiber x) := not_nontrivial_iff_subsingleton.mp fun h => hno ⟨x, h⟩
        exact Module.finrank_zero_of_subsingleton
      by_cases hirr : W.IsIrreducible
      · let S₁ : Fin 1 → {B : EquivBundle G X // B.IsIrreducible} := fun _ => ⟨W, hirr⟩
        let app1 : ∀ x : X, W.fiber x ≃ₗ[ℂ] ∀ i : Fin 1, (S₁ i).1.fiber x := fun _ =>
          { toFun := fun v _ => v
            invFun := fun f => f 0
            left_inv := fun _ => rfl
            right_inv := fun f => funext fun i => by rw [Subsingleton.elim i 0]
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        exact ⟨1, S₁, ⟨{ app := app1, comm := fun _ _ _ _ _ => rfl }⟩⟩
      · have hexU : ∃ U : ∀ x : X, Submodule ℂ (W.fiber x),
            W.IsSubbundle U ∧ (∃ x, U x ≠ ⊥) ∧ (∃ x, U x ≠ ⊤) := by
          by_contra hno
          apply hirr
          refine ⟨hex_nt, fun U hU => ?_⟩
          by_cases hb : ∀ x, U x = ⊥
          · exact Or.inl hb
          · refine Or.inr ?_
            by_contra ht
            have h1 : ∃ x, U x ≠ ⊥ := by
              by_contra h1'; exact hb fun x => Classical.not_not.mp fun hx => h1' ⟨x, hx⟩
            have h2 : ∃ x, U x ≠ ⊤ := by
              by_contra h2'; exact ht fun x => Classical.not_not.mp fun hx => h2' ⟨x, hx⟩
            exact hno ⟨U, hU, h1, h2⟩
        rcases hexU with ⟨U, hUsub, ⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩
        let subB : EquivBundle G X :=
          { fiber := fun x => ↥(U x)
            instAddCommGroup := fun _ => inferInstance
            instModule := fun _ => inferInstance
            instFinite := fun _ => inferInstance
            transport := fun g x y h =>
              { toFun := fun u => ⟨W.transport g x y h u.1, hUsub g x y h u.1 u.2⟩
                map_add' := fun a b => Subtype.ext (map_add _ a.1 b.1)
                map_smul' := fun c a => Subtype.ext (map_smul _ c a.1) }
            transport_one := fun x => by
              ext u; exact LinearMap.congr_fun (W.transport_one x) u.1
            transport_mul := fun g₁ g₂ x y z h₂ h₁ => by
              ext u; exact LinearMap.congr_fun (W.transport_mul g₁ g₂ x y z h₂ h₁) u.1 }
        let quotB : EquivBundle G X :=
          { fiber := fun x => W.fiber x ⧸ U x
            instAddCommGroup := fun _ => inferInstance
            instModule := fun _ => inferInstance
            instFinite := fun _ => inferInstance
            transport := fun g x y h =>
              Submodule.mapQ (U x) (U y) (W.transport g x y h) fun u hu => hUsub g x y h u hu
            transport_one := fun x => by
              apply LinearMap.ext; intro w
              obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective (U x) w
              change Submodule.Quotient.mk (W.transport 1 x x _ v) = Submodule.Quotient.mk v
              rw [W.transport_one x, LinearMap.id_apply]
            transport_mul := fun g₁ g₂ x y z h₂ h₁ => by
              apply LinearMap.ext; intro w
              obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective (U x) w
              change Submodule.Quotient.mk
                  (W.transport g₁ y z h₁ (W.transport g₂ x y h₂ v)) =
                Submodule.Quotient.mk (W.transport (g₁ * g₂) x z _ v)
              rw [← LinearMap.comp_apply, W.transport_mul] }
        have hses : BundleShortExact subB W quotB :=
          ⟨⟨{ app := fun x => (U x).subtype, comm := fun _ _ _ _ => rfl },
            { app := fun x => (U x).mkQ, comm := fun _ _ _ _ => rfl },
            fun x => Subtype.val_injective,
            fun x => Submodule.Quotient.mk_surjective (U x),
            fun x => by rw [Submodule.range_subtype, Submodule.ker_mkQ]⟩⟩
        rcases bundle_shortExact_splits hses with ⟨eW⟩
        have hdim_sum : (∑ x : X, Module.finrank ℂ (subB.fiber x)) +
            (∑ x : X, Module.finrank ℂ (quotB.fiber x)) = n := by
          rw [← Finset.sum_add_distrib, ← hWn]
          refine Finset.sum_congr rfl fun x _ =>
            (add_comm _ _).trans (Submodule.finrank_quotient_add_finrank (U x))
        have hpos1 : 0 < ∑ x : X, Module.finrank ℂ (subB.fiber x) :=
          have : Nontrivial ↥(U x₁) := Submodule.nontrivial_iff_ne_bot.mpr hx₁
          lt_of_lt_of_le Module.finrank_pos
            (Finset.single_le_sum (f := fun x => Module.finrank ℂ (subB.fiber x))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ x₁))
        have hlt1 : (∑ x : X, Module.finrank ℂ (subB.fiber x)) < n := by
          have hlt_x₂ : Module.finrank ℂ ↥(U x₂) < Module.finrank ℂ (W.fiber x₂) :=
            lt_of_le_of_ne (Submodule.finrank_le (U x₂))
              (mt Submodule.eq_top_of_finrank_eq hx₂)
          have hpos2 : 0 < Module.finrank ℂ (quotB.fiber x₂) := by
            have := Submodule.finrank_quotient_add_finrank (U x₂)
            change 0 < Module.finrank ℂ (W.fiber x₂ ⧸ U x₂)
            omega
          have hpos2' : 0 < ∑ x : X, Module.finrank ℂ (quotB.fiber x) :=
            lt_of_lt_of_le hpos2
              (Finset.single_le_sum (f := fun x => Module.finrank ℂ (quotB.fiber x))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ x₂))
          omega
        rcases ih _ hlt1 subB rfl with ⟨k₁, S₁, ⟨e₁⟩⟩
        rcases ih _ (by omega) quotB rfl with ⟨k₂, S₂, ⟨e₂⟩⟩
        let S : Fin (k₁ + k₂) → {B : EquivBundle G X // B.IsIrreducible} := Fin.addCases S₁ S₂
        let joinB : ∀ x : X,
            ((∀ i : Fin k₁, (S₁ i).1.fiber x) × (∀ j : Fin k₂, (S₂ j).1.fiber x)) ≃ₗ[ℂ]
              (∀ l : Fin (k₁ + k₂), (S l).1.fiber x) := fun x =>
          finAddPiEquiv (fun A : {B : EquivBundle G X // B.IsIrreducible} => A.1.fiber x) S₁ S₂
        refine ⟨k₁ + k₂, S, ⟨{
          app := fun x =>
            ((eW.app x).trans (LinearEquiv.prodCongr (e₁.app x) (e₂.app x))).trans (joinB x)
          comm := fun g x y h v => by
            funext l
            have hl : ∀ i : Fin k₁, S (Fin.castAdd k₂ i) = S₁ i := Fin.addCases_left
            have hr : ∀ j : Fin k₂, S (Fin.natAdd k₁ j) = S₂ j := Fin.addCases_right
            change joinB y (e₁.app y (eW.app y (W.transport g x y h v)).1,
                e₂.app y (eW.app y (W.transport g x y h v)).2) l =
              (S l).1.transport g x y h (joinB x (e₁.app x (eW.app x v).1,
                e₂.app x (eW.app x v).2) l)
            rw [eW.comm g x y h v]
            refine Fin.addCases (fun i => ?_) (fun j => ?_) l
            · dsimp only [joinB, finAddPiEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
                AddHom.coe_mk]
              rw [Fin.addCases_left (motive := fun l => (S l).1.fiber y),
                Fin.addCases_left (motive := fun l => (S l).1.fiber x)]
              exact depLinearCast_conj (fun A : {B : EquivBundle G X // B.IsIrreducible} =>
                  A.1.fiber x) (fun A => A.1.fiber y) (fun A => A.1.transport g x y h)
                (hl i).symm _ _ (congrFun (e₁.comm g x y h (eW.app x v).1) i)
            · dsimp only [joinB, finAddPiEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
                AddHom.coe_mk]
              rw [Fin.addCases_right (motive := fun l => (S l).1.fiber y),
                Fin.addCases_right (motive := fun l => (S l).1.fiber x)]
              exact depLinearCast_conj (fun A : {B : EquivBundle G X // B.IsIrreducible} =>
                  A.1.fiber x) (fun A => A.1.fiber y) (fun A => A.1.transport g x y h)
                (hr j).symm _ _ (congrFun (e₂.comm g x y h (eW.app x v).2) j) }⟩⟩

/-- Canonical `ℤ`-linear isomorphism `K_G(X) ≃+ (IrredBundleClass G X → ℤ)` mapping `[V]` to its
multiplicity vector `b ↦ dim_ℂ Hom_G(b, V)`. -/
lemma multiplicity_directSum {G X : Type*} [Group G] [Fintype X] [MulAction G X]
    (b : IrredBundleClass G X) (V W : EquivBundle G X) :
    b.multiplicity (V.directSum W) = b.multiplicity V + b.multiplicity W := by
  refine Quotient.inductionOn b fun B => ?_
  let e : ↥(bundleHomSubmodule B.1 (V.directSum W)) ≃ₗ[ℂ]
      (↥(bundleHomSubmodule B.1 V) × ↥(bundleHomSubmodule B.1 W)) :=
    { toFun := fun f =>
        (⟨fun x => (LinearMap.fst ℂ _ _).comp (f.1 x), fun g x y h =>
            LinearMap.ext fun v => congrArg Prod.fst (LinearMap.congr_fun (f.2 g x y h) v)⟩,
          ⟨fun x => (LinearMap.snd ℂ _ _).comp (f.1 x), fun g x y h =>
            LinearMap.ext fun v => congrArg Prod.snd (LinearMap.congr_fun (f.2 g x y h) v)⟩)
      invFun := fun p =>
        ⟨fun x => LinearMap.prod (p.1.1 x) (p.2.1 x), fun g x y h =>
          LinearMap.ext fun v =>
            Prod.ext (LinearMap.congr_fun (p.1.2 g x y h) v)
              (LinearMap.congr_fun (p.2.2 g x y h) v)⟩
      left_inv := fun f => Subtype.ext (funext fun x => LinearMap.ext fun v => Prod.mk.eta)
      right_inv := fun p => Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact (LinearEquiv.finrank_eq e).trans (Module.finrank_prod)

lemma multiplicity_equiv {G X : Type*} [Group G] [Fintype X] [MulAction G X]
    (b : IrredBundleClass G X) {V W : EquivBundle G X} (e : EquivBundleEquiv V W) :
    b.multiplicity V = b.multiplicity W := by
  refine Quotient.inductionOn b fun B => ?_
  refine LinearEquiv.finrank_eq
    { toFun := fun f =>
        ⟨fun x => (e.app x).toLinearMap.comp (f.1 x), fun g x y h =>
          LinearMap.ext fun v =>
            (congrArg (e.app y) (LinearMap.congr_fun (f.2 g x y h) v)).trans
              (e.comm g x y h (f.1 x v))⟩
      invFun := fun f =>
        ⟨fun x => (e.app x).symm.toLinearMap.comp (f.1 x), fun g x y h =>
          LinearMap.ext fun v =>
            (congrArg (e.app y).symm (LinearMap.congr_fun (f.2 g x y h) v)).trans
              (e.symm.comm g x y h (f.1 x v))⟩
      left_inv := fun f => Subtype.ext (funext fun x => LinearMap.ext fun v =>
        (e.app x).symm_apply_apply _)
      right_inv := fun f => Subtype.ext (funext fun x => LinearMap.ext fun v =>
        (e.app x).apply_symm_apply _)
      map_add' := fun _ _ => Subtype.ext (funext fun _ => LinearMap.comp_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (funext fun _ => LinearMap.comp_smul _ _ _) }

private lemma kgGroup_classOf_directSum {G X : Type*} [Group G] [MulAction G X]
    (V W : EquivBundle G X) :
    KGGroup.classOf (V.directSum W) = KGGroup.classOf V + KGGroup.classOf W := by
  have hses : BundleShortExact V (V.directSum W) W :=
    ⟨⟨{ app := fun x => LinearMap.inl ℂ (V.fiber x) (W.fiber x)
        comm := fun g x y h => LinearMap.ext fun _ =>
          Prod.ext rfl (map_zero (W.transport g x y h)).symm },
      { app := fun x => LinearMap.snd ℂ (V.fiber x) (W.fiber x)
        comm := fun _ _ _ _ => rfl },
      fun _ _ _ h => congrArg Prod.fst h,
      fun _ w => ⟨(0, w), rfl⟩,
      fun x => by
        ext ⟨v, w⟩
        refine ⟨fun ⟨v', hv'⟩ => (Prod.mk.inj hv').2.symm,
          fun hw => ⟨v, Prod.ext rfl hw.symm⟩⟩⟩⟩
  have hmem : FreeAbelianGroup.of (Quotient.mk (bundleSetoid G X) (V.directSum W)) -
      FreeAbelianGroup.of (Quotient.mk (bundleSetoid G X) V) -
      FreeAbelianGroup.of (Quotient.mk (bundleSetoid G X) W) ∈ kgRelSubgroup G X :=
    AddSubgroup.subset_closure ⟨V, V.directSum W, W, hses, rfl⟩
  have h0 : (QuotientAddGroup.mk
      (FreeAbelianGroup.of (Quotient.mk (bundleSetoid G X) (V.directSum W)) -
        FreeAbelianGroup.of (Quotient.mk (bundleSetoid G X) V) -
        FreeAbelianGroup.of (Quotient.mk (bundleSetoid G X) W)) : KGGroup G X) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr hmem
  have hmk : ∀ a b : FreeAbelianGroup (Quotient (bundleSetoid G X)),
      (QuotientAddGroup.mk (a - b) : KGGroup G X) =
        QuotientAddGroup.mk a - QuotientAddGroup.mk b :=
    map_sub (QuotientAddGroup.mk' (kgRelSubgroup G X))
  rw [hmk, hmk] at h0
  change QuotientAddGroup.mk _ = QuotientAddGroup.mk _ + QuotientAddGroup.mk _
  exact eq_of_sub_eq_zero (by
    have h1 : ∀ x y z : KGGroup G X, x - y - z = 0 → x - (y + z) = 0 := fun _ _ _ h => by
      rw [← sub_sub]; exact h
    exact h1 _ _ _ h0)

lemma kgGroup_classOf_equiv {G X : Type*} [Group G] [MulAction G X]
    {V W : EquivBundle G X} (e : EquivBundleEquiv V W) :
    KGGroup.classOf V = KGGroup.classOf W := by
  unfold KGGroup.classOf
  have hq : Quotient.mk (bundleSetoid G X) V = Quotient.mk (bundleSetoid G X) W :=
    Quotient.sound ⟨e⟩
  rw [hq]

private lemma kgGroup_classOf_zero {G X : Type*} [Group G] [MulAction G X] :
    KGGroup.classOf (EquivBundle.zero G X) = 0 := by
  have he : EquivBundleEquiv ((EquivBundle.zero G X).directSum (EquivBundle.zero G X))
      (EquivBundle.zero G X) :=
    { app := fun _ =>
        { toFun := fun _ => PUnit.unit
          invFun := fun _ => (PUnit.unit, PUnit.unit)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      comm := fun _ _ _ _ _ => rfl }
  have h : KGGroup.classOf (EquivBundle.zero G X) + KGGroup.classOf (EquivBundle.zero G X) =
      KGGroup.classOf (EquivBundle.zero G X) + 0 := by
    rw [add_zero, ← kgGroup_classOf_directSum, kgGroup_classOf_equiv he]
  exact add_left_cancel h

lemma kgGroup_classOf_piBundle {G X : Type*} [Group G] [MulAction G X]
    {k : ℕ} (F : Fin k → EquivBundle G X) :
    KGGroup.classOf (piBundle F) = ∑ i : Fin k, KGGroup.classOf (F i) := by
  induction k with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    rw [← kgGroup_classOf_zero (G := G) (X := X)]
    let app0 : ∀ x : X, (∀ i : Fin 0, (F i).fiber x) ≃ₗ[ℂ] PUnit := fun _ =>
      { toFun := fun _ => PUnit.unit
        invFun := fun _ i => Fin.elim0 i
        left_inv := fun _ => funext fun i => Fin.elim0 i
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact kgGroup_classOf_equiv { app := app0, comm := fun _ _ _ _ _ => rfl }
  | succ k ih =>
    let F' : Fin k → EquivBundle G X := fun i => F i.succ
    let appS : ∀ x : X, (∀ i : Fin (k + 1), (F i).fiber x) ≃ₗ[ℂ]
        ((F 0).fiber x × ∀ i : Fin k, (F' i).fiber x) := fun x =>
      { toFun := fun f => (f 0, fun i => f i.succ)
        invFun := fun p i => Fin.cases (motive := fun j => (F j).fiber x) p.1 p.2 i
        left_inv := fun f => funext fun i => Fin.cases rfl (fun _ => rfl) i
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have he : EquivBundleEquiv (piBundle F) ((F 0).directSum (piBundle F')) :=
      { app := appS, comm := fun _ _ _ _ _ => rfl }
    rw [kgGroup_classOf_equiv he, kgGroup_classOf_directSum, ih F', Fin.sum_univ_succ]

/-- Canonical additive equivalence `K_G(X) ≃+ (IrredBundleClass G X → ℤ)` confirming that the
isomorphism classes of irreducible `G`-equivariant complex vector bundles form a `ℤ`-basis of
`K_G(X)`. -/
lemma freeAbGrp_ext {α β : Type*} [AddCommGroup β]
    {f g : FreeAbelianGroup α →+ β}
    (h : ∀ a : α, f (FreeAbelianGroup.of a) = g (FreeAbelianGroup.of a)) : f = g :=
  AddMonoidHom.ext fun x => FreeAbelianGroup.induction_on x
    (f.map_zero.trans g.map_zero.symm) h
    (fun _ ih => by rw [map_neg, map_neg, ih])
    (fun _ _ hx hy => by rw [map_add, map_add, hx, hy])

noncomputable def kgGroupEquivFun (G X : Type) [Group G] [Fintype G] [Fintype X]
    [MulAction G X] : KGGroup G X ≃+ (IrredBundleClass G X → ℤ) := by
  classical
  let multHom : FreeAbelianGroup (Quotient (bundleSetoid G X)) →+ (IrredBundleClass G X → ℤ) :=
    FreeAbelianGroup.lift fun q =>
      Quotient.liftOn q (fun V b => (b.multiplicity V : ℤ)) fun V₁ V₂ ⟨e⟩ =>
        funext fun b => congrArg Nat.cast (multiplicity_equiv b e)
  have hkill : kgRelSubgroup G X ≤ multHom.ker := by
    unfold kgRelSubgroup; rw [AddSubgroup.closure_le]
    rintro _ ⟨V, U, W, hses, rfl⟩
    rcases bundle_shortExact_splits hses with ⟨e⟩
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, map_sub]
    funext b
    simp only [multHom, FreeAbelianGroup.lift_apply_of, Pi.sub_apply, Pi.zero_apply]
    change (b.multiplicity U : ℤ) - (b.multiplicity V : ℤ) - (b.multiplicity W : ℤ) = 0
    rw [multiplicity_equiv b e, multiplicity_directSum]
    push_cast
    ring
  let fwd : KGGroup G X →+ (IrredBundleClass G X → ℤ) :=
    QuotientAddGroup.lift (kgRelSubgroup G X) multHom hkill
  let inv : (IrredBundleClass G X → ℤ) →+ KGGroup G X :=
    { toFun := fun c => ∑ b : IrredBundleClass G X, c b • KGGroup.classOf b.rep
      map_zero' := by simp
      map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib] }
  have hrep_mult : ∀ b₁ b₂ : IrredBundleClass G X,
      b₁.multiplicity b₂.rep = if b₁ = b₂ then 1 else 0 := by
    intro b₁ b₂
    have hmk : Quotient.mk (irredBundleSetoid G X) ⟨b₂.rep, (Quotient.out b₂).2⟩ = b₂ :=
      Quotient.out_eq b₂
    refine Quotient.inductionOn b₁ fun B₁ => ?_
    change Module.finrank ℂ ↥(bundleHomSubmodule B₁.1 b₂.rep) = _
    classical
    change Module.finrank ℂ ↥(bundleHomSubmodule B₁.1 (Quotient.out b₂).1) = _
    rw [finrank_bundleHom_irred B₁.2 (Quotient.out b₂).2]
    conv_rhs => rw [← hmk]
    by_cases h : Nonempty (EquivBundleEquiv B₁.1 (Quotient.out b₂).1)
    · rw [if_pos h]
      exact (if_pos (Quotient.sound h)).symm
    · rw [if_neg h]
      exact (if_neg (fun heq => h (Quotient.exact heq))).symm
  have hclass_expand : ∀ V : EquivBundle G X,
      KGGroup.classOf V =
        ∑ b : IrredBundleClass G X, (b.multiplicity V : ℤ) • KGGroup.classOf b.rep := by
    intro V
    rcases bundle_exists_irred_decomp V with ⟨k, S, ⟨e⟩⟩
    have hV : KGGroup.classOf V = ∑ i : Fin k, KGGroup.classOf (S i).1 :=
      (kgGroup_classOf_equiv e).trans (kgGroup_classOf_piBundle fun i => (S i).1)
    have hSi : ∀ i : Fin k, KGGroup.classOf (S i).1 =
        KGGroup.classOf
                (IrredBundleClass.rep (Quotient.mk (irredBundleSetoid G X) (S i))) := by
      intro i
      rcases Quotient.exact (Quotient.out_eq (Quotient.mk (irredBundleSetoid G X) (S i))) with ⟨ei⟩
      exact kgGroup_classOf_equiv ei.symm
    have hmv : ∀ b : IrredBundleClass G X, b.multiplicity V =
        (Finset.univ.filter fun i : Fin k =>
          Quotient.mk (irredBundleSetoid G X) (S i) = b).card := by
      intro b
      rw [multiplicity_equiv b e]
      have hpi : ∀ (m : ℕ) (T : Fin m → {B : EquivBundle G X // B.IsIrreducible}),
          b.multiplicity (piBundle fun i => (T i).1) =
            ∑ i : Fin m, b.multiplicity (T i).1 := by
        intro m
        induction m with
        | zero =>
          intro T
          simp only [Finset.univ_eq_empty, Finset.sum_empty]
          refine Quotient.inductionOn b fun B => ?_
          have : Subsingleton ↥(bundleHomSubmodule B.1 (piBundle fun i : Fin 0 => (T i).1)) :=
            Subsingleton.intro fun f₁ f₂ =>
              Subtype.ext (funext fun _ => LinearMap.ext fun _ => funext fun i => Fin.elim0 i)
          exact Module.finrank_zero_of_subsingleton
        | succ m ihm =>
          intro T
          let appT : ∀ x : X, (∀ i : Fin (m + 1), (T i).1.fiber x) ≃ₗ[ℂ]
              ((T 0).1.fiber x × ∀ i : Fin m, (T i.succ).1.fiber x) := fun x =>
            { toFun := fun f => (f 0, fun i => f i.succ)
              invFun := fun p i => Fin.cases (motive := fun j => (T j).1.fiber x) p.1 p.2 i
              left_inv := fun f => funext fun i => Fin.cases rfl (fun _ => rfl) i
              right_inv := fun _ => rfl
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          have heT : EquivBundleEquiv (piBundle fun i => (T i).1)
              ((T 0).1.directSum (piBundle fun i : Fin m => (T i.succ).1)) :=
            { app := appT, comm := fun _ _ _ _ _ => rfl }
          rw [multiplicity_equiv b heT, multiplicity_directSum, ihm, Fin.sum_univ_succ]
      rw [hpi k S]
      have hterm : ∀ i : Fin k, b.multiplicity (S i).1 =
          if Quotient.mk (irredBundleSetoid G X) (S i) = b then 1 else 0 := by
        intro i
        let bi : IrredBundleClass G X := Quotient.mk (irredBundleSetoid G X) (S i)
        rcases Quotient.exact (Quotient.out_eq bi) with ⟨ei⟩
        refine (multiplicity_equiv b ei.symm).trans ((hrep_mult b bi).trans ?_)
        by_cases h1 : b = bi
        · rw [if_pos h1]; exact (if_pos h1.symm).symm
        · rw [if_neg h1]; exact (if_neg (Ne.symm h1)).symm
      simp_rw [hterm]
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hV]
    simp_rw [hSi, hmv]
    symm
    calc
      ∑ b : IrredBundleClass G X,
          ((Finset.univ.filter fun i : Fin k =>
            Quotient.mk (irredBundleSetoid G X) (S i) = b).card : ℤ) • KGGroup.classOf b.rep
        = ∑ b : IrredBundleClass G X,
            ∑ i ∈ Finset.univ.filter (fun i : Fin k =>
              Quotient.mk (irredBundleSetoid G X) (S i) = b),
              KGGroup.classOf
                (IrredBundleClass.rep (Quotient.mk (irredBundleSetoid G X) (S i))) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            have hs : ∀ i ∈ Finset.univ.filter (fun i : Fin k =>
                Quotient.mk (irredBundleSetoid G X) (S i) = b),
                KGGroup.classOf
                (IrredBundleClass.rep (Quotient.mk (irredBundleSetoid G X) (S i))) =
                  KGGroup.classOf b.rep := fun i hi => by
              rw [(Finset.mem_filter.mp hi).2]
            rw [Finset.sum_congr rfl hs, Finset.sum_const, natCast_zsmul]
      _ = ∑ i : Fin k, KGGroup.classOf
                (IrredBundleClass.rep (Quotient.mk (irredBundleSetoid G X) (S i))) :=
          Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  refine
    { toFun := fwd
      invFun := inv
      left_inv := fun x => by
        refine QuotientAddGroup.induction_on x fun y => ?_
        change (inv.comp fwd) (QuotientAddGroup.mk y) = QuotientAddGroup.mk y
        let mkHom : FreeAbelianGroup (Quotient (bundleSetoid G X)) →+ KGGroup G X :=
          QuotientAddGroup.mk' (kgRelSubgroup G X)
        have heq_hom : (inv.comp fwd).comp mkHom = mkHom := by
          refine freeAbGrp_ext fun q => ?_
          refine Quotient.inductionOn q fun V => (hclass_expand V).symm
        exact DFunLike.congr_fun heq_hom y
      right_inv := fun c => by
        funext b₀
        simp only [inv, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sum, map_zsmul,
          Finset.sum_apply, Pi.smul_apply]
        have hf : ∀ b : IrredBundleClass G X, fwd (KGGroup.classOf b.rep) b₀ =
            if b₀ = b then (1 : ℤ) else 0 := fun b => by
          change (b₀.multiplicity b.rep : ℤ) = _
          rw [hrep_mult b₀ b]
          by_cases h : b₀ = b <;> simp [h]
        have hterm : ∀ b : IrredBundleClass G X,
            c b • fwd (KGGroup.classOf b.rep) b₀ = if b₀ = b then c b else 0 := fun b => by
          rw [hf b]; by_cases h : b₀ = b <;> simp [h]
        simp_rw [hterm]
        rw [Finset.sum_eq_single b₀]
        · simp
        · intro b _ hne
          simp [hne.symm]
        · intro h
          exact False.elim (h (Finset.mem_univ b₀))
      map_add' := fwd.map_add }

/-- Convolution on `FreeAbelianGroup (Quotient (bundleSetoid G (X × X)))` descends to the
equivariant Grothendieck ring `K_G(X × X)`. -/
private noncomputable def freeConvMul (G X : Type) [Group G] [Fintype X] [MulAction G X] :
    FreeAbelianGroup (Quotient (bundleSetoid G (X × X))) →+
      FreeAbelianGroup (Quotient (bundleSetoid G (X × X))) →+ KGGroup G (X × X) :=
  FreeAbelianGroup.lift fun q₁ =>
    FreeAbelianGroup.lift fun q₂ =>
      Quotient.liftOn₂ q₁ q₂ (fun V W => KGGroup.classOf (V.conv W))
        fun V₁ W₁ V₂ W₂ ⟨e₁⟩ ⟨e₂⟩ =>
        kgGroup_classOf_equiv
          { app := fun p =>
              LinearEquiv.piCongrRight fun y =>
                TensorProduct.congr (e₁.app (p.1, y)) (e₂.app (y, p.2))
            comm := fun g p q hpq f =>
              funext fun y => by
                have hp1 : g • p.1 = q.1 := (Prod.mk.inj hpq).1
                have hp2 : g • p.2 = q.2 := (Prod.mk.inj hpq).2
                have htc :
                  (TensorProduct.congr (e₁.app (q.1, y)) (e₂.app (y, q.2))).toLinearMap.comp
                    (TensorProduct.map
                      (V₁.transport g (p.1, g⁻¹ • y) (q.1, y) (Prod.ext hp1 (smul_inv_smul g y)))
                      (W₁.transport g (g⁻¹ • y, p.2) (y, q.2) (Prod.ext (smul_inv_smul g y) hp2))) =
                  (TensorProduct.map
                      (V₂.transport g (p.1, g⁻¹ • y) (q.1, y) (Prod.ext hp1 (smul_inv_smul g y)))
                      (W₂.transport g (g⁻¹ • y, p.2) (y, q.2)
                        (Prod.ext (smul_inv_smul g y) hp2))).comp
                    (TensorProduct.congr (e₁.app (p.1, g⁻¹ • y))
                      (e₂.app (g⁻¹ • y, p.2))).toLinearMap := by
                  ext v w
                  exact congrArg₂ (· ⊗ₜ[ℂ] ·) (e₁.comm g _ _ _ v) (e₂.comm g _ _ _ w)
                exact LinearMap.congr_fun htc (f (g⁻¹ • y)) }

/-- Left distributivity of tensor product over binary direct products of `ℂ`-modules. -/
private noncomputable def tensorProdLeft (A B C : Type*) [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C] :
    (A × B) ⊗[ℂ] C ≃ₗ[ℂ] (A ⊗[ℂ] C) × (B ⊗[ℂ] C) :=
  let fwd : (A × B) ⊗[ℂ] C →ₗ[ℂ] (A ⊗[ℂ] C) × (B ⊗[ℂ] C) :=
    LinearMap.prod
      (TensorProduct.map (LinearMap.fst ℂ A B) LinearMap.id)
      (TensorProduct.map (LinearMap.snd ℂ A B) LinearMap.id)
  let bwd : (A ⊗[ℂ] C) × (B ⊗[ℂ] C) →ₗ[ℂ] (A × B) ⊗[ℂ] C :=
    (TensorProduct.map (LinearMap.inl ℂ A B) LinearMap.id).coprod
      (TensorProduct.map (LinearMap.inr ℂ A B) LinearMap.id)
  have hbf : bwd.comp fwd = LinearMap.id := TensorProduct.ext' fun ab c => by
    rcases ab with ⟨a, b⟩
    change (a, (0 : B)) ⊗ₜ[ℂ] c + ((0 : A), b) ⊗ₜ[ℂ] c = (a, b) ⊗ₜ[ℂ] c
    rw [← TensorProduct.add_tmul, Prod.mk_add_mk, add_zero, zero_add]
  have h11 : (TensorProduct.map (LinearMap.fst ℂ A B) (LinearMap.id : C →ₗ[ℂ] C)).comp
      (TensorProduct.map (LinearMap.inl ℂ A B) LinearMap.id) = LinearMap.id :=
    TensorProduct.ext' fun _ _ => rfl
  have h12 : (TensorProduct.map (LinearMap.fst ℂ A B) (LinearMap.id : C →ₗ[ℂ] C)).comp
      (TensorProduct.map (LinearMap.inr ℂ A B) LinearMap.id) = 0 :=
    TensorProduct.ext' fun _ c => (by simp : (0 : A) ⊗ₜ[ℂ] c = 0)
  have h21 : (TensorProduct.map (LinearMap.snd ℂ A B) (LinearMap.id : C →ₗ[ℂ] C)).comp
      (TensorProduct.map (LinearMap.inl ℂ A B) LinearMap.id) = 0 :=
    TensorProduct.ext' fun _ c => (by simp : (0 : B) ⊗ₜ[ℂ] c = 0)
  have h22 : (TensorProduct.map (LinearMap.snd ℂ A B) (LinearMap.id : C →ₗ[ℂ] C)).comp
      (TensorProduct.map (LinearMap.inr ℂ A B) LinearMap.id) = LinearMap.id :=
    TensorProduct.ext' fun _ _ => rfl
  { toFun := fwd
    invFun := bwd
    left_inv := fun t => LinearMap.congr_fun hbf t
    right_inv := fun ⟨x, y⟩ => Prod.ext
      (by
        change (TensorProduct.map (LinearMap.fst ℂ A B) LinearMap.id) (bwd (x, y)) = x
        simp only [bwd, LinearMap.coprod_apply, map_add]
        exact (congrArg₂ (· + ·) (LinearMap.congr_fun h11 x)
          (LinearMap.congr_fun h12 y)).trans (add_zero x))
      (by
        change (TensorProduct.map (LinearMap.snd ℂ A B) LinearMap.id) (bwd (x, y)) = y
        simp only [bwd, LinearMap.coprod_apply, map_add]
        exact (congrArg₂ (· + ·) (LinearMap.congr_fun h21 x)
          (LinearMap.congr_fun h22 y)).trans (zero_add y))
    map_add' := fwd.map_add
    map_smul' := fwd.map_smul }

/-- Right distributivity of tensor product over binary direct products of `ℂ`-modules. -/
private noncomputable def tensorProdRight (A B C : Type*) [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C] :
    A ⊗[ℂ] (B × C) ≃ₗ[ℂ] (A ⊗[ℂ] B) × (A ⊗[ℂ] C) :=
  let fwd : A ⊗[ℂ] (B × C) →ₗ[ℂ] (A ⊗[ℂ] B) × (A ⊗[ℂ] C) :=
    LinearMap.prod
      (TensorProduct.map LinearMap.id (LinearMap.fst ℂ B C))
      (TensorProduct.map LinearMap.id (LinearMap.snd ℂ B C))
  let bwd : (A ⊗[ℂ] B) × (A ⊗[ℂ] C) →ₗ[ℂ] A ⊗[ℂ] (B × C) :=
    (TensorProduct.map LinearMap.id (LinearMap.inl ℂ B C)).coprod
      (TensorProduct.map LinearMap.id (LinearMap.inr ℂ B C))
  have hbf : bwd.comp fwd = LinearMap.id := TensorProduct.ext' fun a bc => by
    rcases bc with ⟨b, c⟩
    change a ⊗ₜ[ℂ] (b, (0 : C)) + a ⊗ₜ[ℂ] ((0 : B), c) = a ⊗ₜ[ℂ] (b, c)
    rw [← TensorProduct.tmul_add, Prod.mk_add_mk, add_zero, zero_add]
  have h11 : (TensorProduct.map (LinearMap.id : A →ₗ[ℂ] A) (LinearMap.fst ℂ B C)).comp
      (TensorProduct.map LinearMap.id (LinearMap.inl ℂ B C)) = LinearMap.id :=
    TensorProduct.ext' fun _ _ => rfl
  have h12 : (TensorProduct.map (LinearMap.id : A →ₗ[ℂ] A) (LinearMap.fst ℂ B C)).comp
      (TensorProduct.map LinearMap.id (LinearMap.inr ℂ B C)) = 0 :=
    TensorProduct.ext' fun a _ => (by simp : a ⊗ₜ[ℂ] (0 : B) = 0)
  have h21 : (TensorProduct.map (LinearMap.id : A →ₗ[ℂ] A) (LinearMap.snd ℂ B C)).comp
      (TensorProduct.map LinearMap.id (LinearMap.inl ℂ B C)) = 0 :=
    TensorProduct.ext' fun a _ => (by simp : a ⊗ₜ[ℂ] (0 : C) = 0)
  have h22 : (TensorProduct.map (LinearMap.id : A →ₗ[ℂ] A) (LinearMap.snd ℂ B C)).comp
      (TensorProduct.map LinearMap.id (LinearMap.inr ℂ B C)) = LinearMap.id :=
    TensorProduct.ext' fun _ _ => rfl
  { toFun := fwd
    invFun := bwd
    left_inv := fun t => LinearMap.congr_fun hbf t
    right_inv := fun ⟨x, y⟩ => Prod.ext
      (by
        change (TensorProduct.map LinearMap.id (LinearMap.fst ℂ B C)) (bwd (x, y)) = x
        simp only [bwd, LinearMap.coprod_apply, map_add]
        exact (congrArg₂ (· + ·) (LinearMap.congr_fun h11 x)
          (LinearMap.congr_fun h12 y)).trans (add_zero x))
      (by
        change (TensorProduct.map LinearMap.id (LinearMap.snd ℂ B C)) (bwd (x, y)) = y
        simp only [bwd, LinearMap.coprod_apply, map_add]
        exact (congrArg₂ (· + ·) (LinearMap.congr_fun h21 x)
          (LinearMap.congr_fun h22 y)).trans (zero_add y))
    map_add' := fwd.map_add
    map_smul' := fwd.map_smul }

/-- Coordinatewise splitting `(∀ i, A i × B i) ≃ₗ[ℂ] (∀ i, A i) × (∀ i, B i)`. -/
private def piProdSplit {ι : Type*} (A B : ι → Type*)
    [∀ i, AddCommGroup (A i)] [∀ i, Module ℂ (A i)]
    [∀ i, AddCommGroup (B i)] [∀ i, Module ℂ (B i)] :
    (∀ i, A i × B i) ≃ₗ[ℂ] (∀ i, A i) × (∀ i, B i) where
  toFun f := (fun i => (f i).1, fun i => (f i).2)
  invFun p i := (p.1 i, p.2 i)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Left distributivity of tensor product over finite products of `ℂ`-modules. -/
private noncomputable def tensorPiLeft {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : ι → Type*) [∀ i, AddCommGroup (F i)] [∀ i, Module ℂ (F i)]
    (C : Type*) [AddCommGroup C] [Module ℂ C] :
    (∀ i, F i) ⊗[ℂ] C ≃ₗ[ℂ] ∀ i, F i ⊗[ℂ] C :=
  let fwd : (∀ i, F i) ⊗[ℂ] C →ₗ[ℂ] ∀ i, F i ⊗[ℂ] C :=
    LinearMap.pi fun i => TensorProduct.map (LinearMap.proj i) LinearMap.id
  let bwd : (∀ i, F i ⊗[ℂ] C) →ₗ[ℂ] (∀ i, F i) ⊗[ℂ] C :=
    ∑ i : ι, (TensorProduct.map (LinearMap.single ℂ F i) LinearMap.id).comp (LinearMap.proj i)
  have hbf : bwd.comp fwd = LinearMap.id := TensorProduct.ext' fun f c => by
    simp only [bwd, fwd, LinearMap.coe_comp, Function.comp_apply, LinearMap.sum_apply,
      LinearMap.pi_apply, LinearMap.proj_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearMap.single_apply]
    rw [← TensorProduct.sum_tmul]
    congr 1; funext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
    · exact Pi.single_eq_same j (f j)
    · intro i _ hij; exact Pi.single_eq_of_ne hij.symm (f i)
    · intro ha; exact False.elim (ha (Finset.mem_univ j))
  { toFun := fwd
    invFun := bwd
    left_inv := fun t => LinearMap.congr_fun hbf t
    right_inv := fun g => funext fun k => by
      have hbwd : bwd g =
          ∑ j : ι, (TensorProduct.map (LinearMap.single ℂ F j) LinearMap.id) (g j) :=
        by simp only [bwd, LinearMap.sum_apply, LinearMap.coe_comp, Function.comp_apply,
          LinearMap.proj_apply]
      change (TensorProduct.map (LinearMap.proj k) LinearMap.id) (bwd g) = g k
      rw [hbwd, map_sum, Finset.sum_eq_single k]
      · have hk : (TensorProduct.map (LinearMap.proj k) (LinearMap.id : C →ₗ[ℂ] C)).comp
            (TensorProduct.map (LinearMap.single ℂ F k) LinearMap.id) = LinearMap.id :=
          TensorProduct.ext' fun v c => by
            change (Pi.single k v : ∀ i, F i) k ⊗ₜ[ℂ] c = v ⊗ₜ[ℂ] c
            rw [Pi.single_eq_same]
        exact LinearMap.congr_fun hk (g k)
      · intro j _ hjk_ne
        have hj : (TensorProduct.map (LinearMap.proj k) (LinearMap.id : C →ₗ[ℂ] C)).comp
            (TensorProduct.map (LinearMap.single ℂ F j) LinearMap.id) = 0 :=
          TensorProduct.ext' fun v c => by
            change (Pi.single j v : ∀ i, F i) k ⊗ₜ[ℂ] c = 0
            rw [Pi.single_eq_of_ne hjk_ne.symm]; simp
        exact LinearMap.congr_fun hj (g j)
      · intro ha; exact False.elim (ha (Finset.mem_univ k))
    map_add' := fwd.map_add
    map_smul' := fwd.map_smul }

/-- Right distributivity of tensor product over finite products of `ℂ`-modules. -/
private noncomputable def tensorPiRight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Type*) [AddCommGroup A] [Module ℂ A]
    (F : ι → Type*) [∀ i, AddCommGroup (F i)] [∀ i, Module ℂ (F i)] :
    A ⊗[ℂ] (∀ i, F i) ≃ₗ[ℂ] ∀ i, A ⊗[ℂ] F i :=
  let fwd : A ⊗[ℂ] (∀ i, F i) →ₗ[ℂ] ∀ i, A ⊗[ℂ] F i :=
    LinearMap.pi fun i => TensorProduct.map LinearMap.id (LinearMap.proj i)
  let bwd : (∀ i, A ⊗[ℂ] F i) →ₗ[ℂ] A ⊗[ℂ] (∀ i, F i) :=
    ∑ i : ι, (TensorProduct.map LinearMap.id (LinearMap.single ℂ F i)).comp (LinearMap.proj i)
  have hbf : bwd.comp fwd = LinearMap.id := TensorProduct.ext' fun a f => by
    simp only [bwd, fwd, LinearMap.coe_comp, Function.comp_apply, LinearMap.sum_apply,
      LinearMap.pi_apply, LinearMap.proj_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearMap.single_apply]
    rw [← TensorProduct.tmul_sum]
    congr 1; funext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
    · exact Pi.single_eq_same j (f j)
    · intro i _ hij; exact Pi.single_eq_of_ne hij.symm (f i)
    · intro ha; exact False.elim (ha (Finset.mem_univ j))
  { toFun := fwd
    invFun := bwd
    left_inv := fun t => LinearMap.congr_fun hbf t
    right_inv := fun g => funext fun k => by
      have hbwd : bwd g =
          ∑ j : ι, (TensorProduct.map LinearMap.id (LinearMap.single ℂ F j)) (g j) :=
        by simp only [bwd, LinearMap.sum_apply, LinearMap.coe_comp, Function.comp_apply,
          LinearMap.proj_apply]
      change (TensorProduct.map LinearMap.id (LinearMap.proj k)) (bwd g) = g k
      rw [hbwd, map_sum, Finset.sum_eq_single k]
      · have hk : (TensorProduct.map (LinearMap.id : A →ₗ[ℂ] A) (LinearMap.proj k)).comp
            (TensorProduct.map LinearMap.id (LinearMap.single ℂ F k)) = LinearMap.id :=
          TensorProduct.ext' fun a v => by
            change a ⊗ₜ[ℂ] (Pi.single k v : ∀ i, F i) k = a ⊗ₜ[ℂ] v
            rw [Pi.single_eq_same]
        exact LinearMap.congr_fun hk (g k)
      · intro j _ hjk_ne
        have hj : (TensorProduct.map (LinearMap.id : A →ₗ[ℂ] A) (LinearMap.proj k)).comp
            (TensorProduct.map LinearMap.id (LinearMap.single ℂ F j)) = 0 :=
          TensorProduct.ext' fun a v => by
            change a ⊗ₜ[ℂ] (Pi.single j v : ∀ i, F i) k = 0
            rw [Pi.single_eq_of_ne hjk_ne.symm]; simp
        exact LinearMap.congr_fun hj (g j)
      · intro ha; exact False.elim (ha (Finset.mem_univ k))
    map_add' := fwd.map_add
    map_smul' := fwd.map_smul }

/-- Convolution induces a unique bilinear multiplication on `K_G(X × X)` satisfying
`[V] * [W] = [V ⋆ W]` and `1 = [1_X]`, making `K_G(X × X)` an associative unital ring. -/
private lemma kgGroup_conv_wellDefined (G X : Type) [Group G] [Finite G] [Fintype X]
    [MulAction G X] :
    (∀ r ∈ kgRelSubgroup G (X × X), ∀ y, freeConvMul G X r y = 0) ∧
      (∀ x, ∀ r ∈ kgRelSubgroup G (X × X), freeConvMul G X x r = 0) := by
  let _ : Fintype G := Fintype.ofFinite G
  have hleft_add : ∀ V₁ V₂ W : EquivBundle G (X × X),
      KGGroup.classOf ((V₁.directSum V₂).conv W) =
        KGGroup.classOf (V₁.conv W) + KGGroup.classOf (V₂.conv W) := by
    intro V₁ V₂ W
    rw [← kgGroup_classOf_directSum]
    refine kgGroup_classOf_equiv
      { app := fun p =>
          (LinearEquiv.piCongrRight fun y =>
            tensorProdLeft (V₁.fiber (p.1, y)) (V₂.fiber (p.1, y)) (W.fiber (y, p.2))).trans
            (piProdSplit (fun y => V₁.fiber (p.1, y) ⊗[ℂ] W.fiber (y, p.2))
              (fun y => V₂.fiber (p.1, y) ⊗[ℂ] W.fiber (y, p.2)))
        comm := fun g p q hpq f => by
          have hp1 : g • p.1 = q.1 := (Prod.mk.inj hpq).1
          have hp2 : g • p.2 = q.2 := (Prod.mk.inj hpq).2
          have h1 : ∀ y : X,
              (tensorProdLeft (V₁.fiber (q.1, y)) (V₂.fiber (q.1, y))
                (W.fiber (y, q.2))).toLinearMap.comp
                (TensorProduct.map
                  ((V₁.directSum V₂).transport g (p.1, g⁻¹ • y) (q.1, y)
                    (Prod.ext hp1 (smul_inv_smul g y)))
                  (W.transport g (g⁻¹ • y, p.2) (y, q.2)
                    (Prod.ext (smul_inv_smul g y) hp2))) =
              (LinearMap.prodMap
                (TensorProduct.map
                  (V₁.transport g (p.1, g⁻¹ • y) (q.1, y) (Prod.ext hp1 (smul_inv_smul g y)))
                  (W.transport g (g⁻¹ • y, p.2) (y, q.2) (Prod.ext (smul_inv_smul g y) hp2)))
                (TensorProduct.map
                  (V₂.transport g (p.1, g⁻¹ • y) (q.1, y) (Prod.ext hp1 (smul_inv_smul g y)))
                  (W.transport g (g⁻¹ • y, p.2) (y, q.2)
                    (Prod.ext (smul_inv_smul g y) hp2)))).comp
                (tensorProdLeft (V₁.fiber (p.1, g⁻¹ • y)) (V₂.fiber (p.1, g⁻¹ • y))
                  (W.fiber (g⁻¹ • y, p.2))).toLinearMap := fun _ => by
            exact TensorProduct.ext' fun ⟨_, _⟩ _ => rfl
          exact Prod.ext
            (funext fun y => congrArg Prod.fst (LinearMap.congr_fun (h1 y) (f (g⁻¹ • y))))
            (funext fun y => congrArg Prod.snd (LinearMap.congr_fun (h1 y) (f (g⁻¹ • y)))) }
  have hright_add : ∀ V W₁ W₂ : EquivBundle G (X × X),
      KGGroup.classOf (V.conv (W₁.directSum W₂)) =
        KGGroup.classOf (V.conv W₁) + KGGroup.classOf (V.conv W₂) := by
    intro V W₁ W₂
    rw [← kgGroup_classOf_directSum]
    refine kgGroup_classOf_equiv
      { app := fun p =>
          (LinearEquiv.piCongrRight fun y =>
            tensorProdRight (V.fiber (p.1, y)) (W₁.fiber (y, p.2)) (W₂.fiber (y, p.2))).trans
            (piProdSplit (fun y => V.fiber (p.1, y) ⊗[ℂ] W₁.fiber (y, p.2))
              (fun y => V.fiber (p.1, y) ⊗[ℂ] W₂.fiber (y, p.2)))
        comm := fun g p q hpq f => by
          have hp1 : g • p.1 = q.1 := (Prod.mk.inj hpq).1
          have hp2 : g • p.2 = q.2 := (Prod.mk.inj hpq).2
          have h1 : ∀ y : X,
              (tensorProdRight (V.fiber (q.1, y)) (W₁.fiber (y, q.2))
                (W₂.fiber (y, q.2))).toLinearMap.comp
                (TensorProduct.map
                  (V.transport g (p.1, g⁻¹ • y) (q.1, y) (Prod.ext hp1 (smul_inv_smul g y)))
                  ((W₁.directSum W₂).transport g (g⁻¹ • y, p.2) (y, q.2)
                    (Prod.ext (smul_inv_smul g y) hp2))) =
              (LinearMap.prodMap
                (TensorProduct.map
                  (V.transport g (p.1, g⁻¹ • y) (q.1, y) (Prod.ext hp1 (smul_inv_smul g y)))
                  (W₁.transport g (g⁻¹ • y, p.2) (y, q.2) (Prod.ext (smul_inv_smul g y) hp2)))
                (TensorProduct.map
                  (V.transport g (p.1, g⁻¹ • y) (q.1, y) (Prod.ext hp1 (smul_inv_smul g y)))
                  (W₂.transport g (g⁻¹ • y, p.2) (y, q.2)
                    (Prod.ext (smul_inv_smul g y) hp2)))).comp
                (tensorProdRight (V.fiber (p.1, g⁻¹ • y)) (W₁.fiber (g⁻¹ • y, p.2))
                  (W₂.fiber (g⁻¹ • y, p.2))).toLinearMap := fun _ => by
            exact TensorProduct.ext' fun _ ⟨_, _⟩ => rfl
          exact Prod.ext
            (funext fun y => congrArg Prod.fst (LinearMap.congr_fun (h1 y) (f (g⁻¹ • y))))
            (funext fun y => congrArg Prod.snd (LinearMap.congr_fun (h1 y) (f (g⁻¹ • y)))) }
  refine ⟨?_, ?_⟩
  · have hle : kgRelSubgroup G (X × X) ≤ (freeConvMul G X).ker := by
      unfold kgRelSubgroup; rw [AddSubgroup.closure_le]
      rintro _ ⟨V, U, W, hses, rfl⟩
      rcases bundle_shortExact_splits hses with ⟨e⟩
      rw [SetLike.mem_coe, AddMonoidHom.mem_ker]
      refine freeAbGrp_ext fun q₂ => Quotient.inductionOn q₂ fun Z => ?_
      simp only [map_sub, AddMonoidHom.sub_apply, AddMonoidHom.zero_apply, freeConvMul,
        FreeAbelianGroup.lift_apply_of]
      have hqe : Quotient.mk (bundleSetoid G (X × X)) U = Quotient.mk _ (V.directSum W) :=
        Quotient.sound ⟨e⟩
      have heZ : KGGroup.classOf (U.conv Z) = KGGroup.classOf ((V.directSum W).conv Z) := by
        change freeConvMul G X (FreeAbelianGroup.of (Quotient.mk _ U))
            (FreeAbelianGroup.of (Quotient.mk _ Z)) =
          freeConvMul G X (FreeAbelianGroup.of (Quotient.mk _ (V.directSum W)))
            (FreeAbelianGroup.of (Quotient.mk _ Z))
        rw [hqe]
      change KGGroup.classOf (U.conv Z) - KGGroup.classOf (V.conv Z) -
        KGGroup.classOf (W.conv Z) = 0
      rw [heZ, hleft_add]; abel
    exact fun r hr y => by
      have h0 : freeConvMul G X r = 0 := hle hr
      rw [h0, AddMonoidHom.zero_apply]
  · intro x
    have hle : kgRelSubgroup G (X × X) ≤ (freeConvMul G X x).ker := by
      unfold kgRelSubgroup; rw [AddSubgroup.closure_le]
      rintro _ ⟨V, U, W, hses, rfl⟩
      rcases bundle_shortExact_splits hses with ⟨e⟩
      rw [SetLike.mem_coe, AddMonoidHom.mem_ker]
      let evalR : FreeAbelianGroup (Quotient (bundleSetoid G (X × X))) →+ KGGroup G (X × X) :=
        { toFun := fun z => freeConvMul G X z
            (FreeAbelianGroup.of (Quotient.mk _ U) -
              FreeAbelianGroup.of (Quotient.mk _ V) - FreeAbelianGroup.of (Quotient.mk _ W))
          map_zero' := by rw [map_zero, AddMonoidHom.zero_apply]
          map_add' := fun a b => by rw [map_add, AddMonoidHom.add_apply] }
      have h0 : evalR = 0 := freeAbGrp_ext fun q₁ => Quotient.inductionOn q₁ fun Z => by
        simp only [evalR, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sub, freeConvMul,
          FreeAbelianGroup.lift_apply_of, AddMonoidHom.zero_apply]
        have hqe : Quotient.mk (bundleSetoid G (X × X)) U = Quotient.mk _ (V.directSum W) :=
          Quotient.sound ⟨e⟩
        have hZe : KGGroup.classOf (Z.conv U) = KGGroup.classOf (Z.conv (V.directSum W)) := by
          change freeConvMul G X (FreeAbelianGroup.of (Quotient.mk _ Z))
              (FreeAbelianGroup.of (Quotient.mk _ U)) =
            freeConvMul G X (FreeAbelianGroup.of (Quotient.mk _ Z))
              (FreeAbelianGroup.of (Quotient.mk _ (V.directSum W)))
          rw [hqe]
        change KGGroup.classOf (Z.conv U) - KGGroup.classOf (Z.conv V) -
          KGGroup.classOf (Z.conv W) = 0
        rw [hZe, hright_add]; abel
      exact DFunLike.congr_fun h0 x
    exact fun r hr => hle hr

/-- Bilinear convolution multiplication on `K_G(X × X)`. -/
private noncomputable def kgConvHom (G X : Type) [Group G] [Fintype G] [Fintype X]
    [MulAction G X] : KGGroup G (X × X) →+ KGGroup G (X × X) →+ KGGroup G (X × X) :=
  QuotientAddGroup.lift (kgRelSubgroup G (X × X))
    { toFun := fun x =>
        QuotientAddGroup.lift (kgRelSubgroup G (X × X)) (freeConvMul G X x)
          ((kgGroup_conv_wellDefined G X).2 x)
      map_zero' := AddMonoidHom.ext fun y => QuotientAddGroup.induction_on y fun z => by
        change (freeConvMul G X 0) z = 0; rw [map_zero, AddMonoidHom.zero_apply]
      map_add' := fun x₁ x₂ => AddMonoidHom.ext fun y =>
        QuotientAddGroup.induction_on y fun z => by
          change (freeConvMul G X (x₁ + x₂)) z =
            (freeConvMul G X x₁) z + (freeConvMul G X x₂) z
          rw [map_add, AddMonoidHom.add_apply] }
    fun r hr => AddMonoidHom.ext fun y =>
      QuotientAddGroup.induction_on y fun z => (kgGroup_conv_wellDefined G X).1 r hr z

private lemma kgConv_assoc {G X : Type} [Group G] [Fintype G] [Fintype X] [MulAction G X]
    (a b c : KGGroup G (X × X)) :
    kgConvHom G X (kgConvHom G X a b) c = kgConvHom G X a (kgConvHom G X b c) := by
  classical
  have honBundle : ∀ U V W : EquivBundle G (X × X),
      KGGroup.classOf ((U.conv V).conv W) = KGGroup.classOf (U.conv (V.conv W)) := by
    intro U V W
    let curL : ∀ p : X × X,
        (∀ z y : X, (U.fiber (p.1, y) ⊗[ℂ] V.fiber (y, z)) ⊗[ℂ] W.fiber (z, p.2)) ≃ₗ[ℂ]
          (∀ q : X × X, (U.fiber (p.1, q.1) ⊗[ℂ] V.fiber (q.1, q.2)) ⊗[ℂ] W.fiber (q.2, p.2)) :=
      fun _ =>
        { toFun := fun f q => f q.2 q.1
          invFun := fun f z y => f (y, z)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
    let curR : ∀ p : X × X,
        (∀ y z : X, U.fiber (p.1, y) ⊗[ℂ] (V.fiber (y, z) ⊗[ℂ] W.fiber (z, p.2))) ≃ₗ[ℂ]
          (∀ q : X × X, U.fiber (p.1, q.1) ⊗[ℂ] (V.fiber (q.1, q.2) ⊗[ℂ] W.fiber (q.2, p.2))) :=
      fun _ =>
        { toFun := fun f q => f q.1 q.2
          invFun := fun f y z => f (y, z)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
    let leftE : ∀ p : X × X, ((U.conv V).conv W).fiber p ≃ₗ[ℂ]
        (∀ q : X × X, (U.fiber (p.1, q.1) ⊗[ℂ] V.fiber (q.1, q.2)) ⊗[ℂ] W.fiber (q.2, p.2)) :=
      fun p => (LinearEquiv.piCongrRight fun z =>
        tensorPiLeft (fun y => U.fiber (p.1, y) ⊗[ℂ] V.fiber (y, z)) (W.fiber (z, p.2))).trans
        (curL p)
    let rightE : ∀ p : X × X, (U.conv (V.conv W)).fiber p ≃ₗ[ℂ]
        (∀ q : X × X, U.fiber (p.1, q.1) ⊗[ℂ] (V.fiber (q.1, q.2) ⊗[ℂ] W.fiber (q.2, p.2))) :=
      fun p => (LinearEquiv.piCongrRight fun y =>
        tensorPiRight (U.fiber (p.1, y)) (fun z => V.fiber (y, z) ⊗[ℂ] W.fiber (z, p.2))).trans
        (curR p)
    let midE : ∀ p : X × X,
        (∀ q : X × X, (U.fiber (p.1, q.1) ⊗[ℂ] V.fiber (q.1, q.2)) ⊗[ℂ] W.fiber (q.2, p.2)) ≃ₗ[ℂ]
          (∀ q : X × X, U.fiber (p.1, q.1) ⊗[ℂ] (V.fiber (q.1, q.2) ⊗[ℂ] W.fiber (q.2, p.2))) :=
      fun p => LinearEquiv.piCongrRight fun q =>
        TensorProduct.assoc ℂ (U.fiber (p.1, q.1)) (V.fiber (q.1, q.2)) (W.fiber (q.2, p.2))
    refine kgGroup_classOf_equiv
      { app := fun p => ((leftE p).trans (midE p)).trans (rightE p).symm
        comm := fun g p p' hp f => by
          apply (rightE p').injective
          simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
          funext ⟨y, z⟩
          have hp1 : g • p.1 = p'.1 := (Prod.mk.inj hp).1
          have hp2 : g • p.2 = p'.2 := (Prod.mk.inj hp).2
          have hl : (TensorProduct.map (LinearMap.proj y)
              (LinearMap.id : W.fiber (z, p'.2) →ₗ[ℂ] W.fiber (z, p'.2))).comp
              (TensorProduct.map
                ((U.conv V).transport g (p.1, g⁻¹ • z) (p'.1, z)
                  (Prod.ext hp1 (smul_inv_smul g z)))
                (W.transport g (g⁻¹ • z, p.2) (z, p'.2)
                  (Prod.ext (smul_inv_smul g z) hp2))) =
            (TensorProduct.map
              (TensorProduct.map
                (U.transport g (p.1, g⁻¹ • y) (p'.1, y) (Prod.ext hp1 (smul_inv_smul g y)))
                (V.transport g (g⁻¹ • y, g⁻¹ • z) (y, z)
                  (Prod.ext (smul_inv_smul g y) (smul_inv_smul g z))))
              (W.transport g (g⁻¹ • z, p.2) (z, p'.2) (Prod.ext (smul_inv_smul g z) hp2))).comp
              (TensorProduct.map (LinearMap.proj (g⁻¹ • y)) LinearMap.id) := by
            ext uv w; rfl
          have hr : (TensorProduct.map
              (LinearMap.id : U.fiber (p'.1, y) →ₗ[ℂ] U.fiber (p'.1, y))
              (LinearMap.proj z)).comp
              (TensorProduct.map
                (U.transport g (p.1, g⁻¹ • y) (p'.1, y) (Prod.ext hp1 (smul_inv_smul g y)))
                ((V.conv W).transport g (g⁻¹ • y, p.2) (y, p'.2)
                  (Prod.ext (smul_inv_smul g y) hp2))) =
            (TensorProduct.map
              (U.transport g (p.1, g⁻¹ • y) (p'.1, y) (Prod.ext hp1 (smul_inv_smul g y)))
              (TensorProduct.map
                (V.transport g (g⁻¹ • y, g⁻¹ • z) (y, z)
                  (Prod.ext (smul_inv_smul g y) (smul_inv_smul g z)))
                (W.transport g (g⁻¹ • z, p.2) (z, p'.2)
                  (Prod.ext (smul_inv_smul g z) hp2)))).comp
              (TensorProduct.map LinearMap.id (LinearMap.proj (g⁻¹ • z))) := by
            ext u vw; rfl
          have ha : (TensorProduct.assoc ℂ (U.fiber (p'.1, y)) (V.fiber (y, z))
              (W.fiber (z, p'.2))).toLinearMap.comp
              (TensorProduct.map
                (TensorProduct.map
                  (U.transport g (p.1, g⁻¹ • y) (p'.1, y) (Prod.ext hp1 (smul_inv_smul g y)))
                  (V.transport g (g⁻¹ • y, g⁻¹ • z) (y, z)
                    (Prod.ext (smul_inv_smul g y) (smul_inv_smul g z))))
                (W.transport g (g⁻¹ • z, p.2) (z, p'.2)
                  (Prod.ext (smul_inv_smul g z) hp2))) =
            (TensorProduct.map
              (U.transport g (p.1, g⁻¹ • y) (p'.1, y) (Prod.ext hp1 (smul_inv_smul g y)))
              (TensorProduct.map
                (V.transport g (g⁻¹ • y, g⁻¹ • z) (y, z)
                  (Prod.ext (smul_inv_smul g y) (smul_inv_smul g z)))
                (W.transport g (g⁻¹ • z, p.2) (z, p'.2)
                  (Prod.ext (smul_inv_smul g z) hp2)))).comp
              (TensorProduct.assoc ℂ (U.fiber (p.1, g⁻¹ • y)) (V.fiber (g⁻¹ • y, g⁻¹ • z))
                (W.fiber (g⁻¹ • z, p.2))).toLinearMap := by
            ext u v w; rfl
          let s := (rightE p).symm (midE p (leftE p f))
          have hL1 := congrArg
            (TensorProduct.assoc ℂ (U.fiber (p'.1, y)) (V.fiber (y, z)) (W.fiber (z, p'.2)))
            (LinearMap.congr_fun hl (f (g⁻¹ • z)))
          have hA1 := LinearMap.congr_fun ha
            ((TensorProduct.map (LinearMap.proj (g⁻¹ • y)) LinearMap.id) (f (g⁻¹ • z)))
          have hR1 := LinearMap.congr_fun hr (s (g⁻¹ • y))
          have hs_eval :
              (TensorProduct.map LinearMap.id (LinearMap.proj (g⁻¹ • z))) (s (g⁻¹ • y)) =
              (TensorProduct.assoc ℂ (U.fiber (p.1, g⁻¹ • y)) (V.fiber (g⁻¹ • y, g⁻¹ • z))
                (W.fiber (g⁻¹ • z, p.2)))
                ((TensorProduct.map (LinearMap.proj (g⁻¹ • y)) LinearMap.id) (f (g⁻¹ • z))) :=
            congrFun ((rightE p).apply_symm_apply (midE p (leftE p f))) (g⁻¹ • y, g⁻¹ • z)
          exact (hL1.trans hA1).trans ((congrArg _ hs_eval.symm).trans hR1.symm) }
  let mkHom : FreeAbelianGroup (Quotient (bundleSetoid G (X × X))) →+ KGGroup G (X × X) :=
    QuotientAddGroup.mk' (kgRelSubgroup G (X × X))
  refine QuotientAddGroup.induction_on a fun fa =>
    QuotientAddGroup.induction_on b fun fb =>
      QuotientAddGroup.induction_on c fun fc => ?_
  have hL0 : ∀ x, kgConvHom G X 0 x = 0 := fun x =>
    DFunLike.congr_fun (map_zero (kgConvHom G X)) x
  have hLa : ∀ x₁ x₂ y, kgConvHom G X (x₁ + x₂) y =
      kgConvHom G X x₁ y + kgConvHom G X x₂ y :=
    fun x₁ x₂ y => DFunLike.congr_fun (map_add (kgConvHom G X) x₁ x₂) y
  let mulL : FreeAbelianGroup (Quotient (bundleSetoid G (X × X))) →+
      FreeAbelianGroup (Quotient (bundleSetoid G (X × X))) →+
      FreeAbelianGroup (Quotient (bundleSetoid G (X × X))) →+ KGGroup G (X × X) :=
    { toFun := fun x =>
        { toFun := fun y => (kgConvHom G X (kgConvHom G X (mkHom x) (mkHom y))).comp mkHom
          map_zero' := AddMonoidHom.ext fun z => by
            change kgConvHom G X (kgConvHom G X (mkHom x) (mkHom 0)) (mkHom z) = 0
            rw [mkHom.map_zero, (kgConvHom G X (mkHom x)).map_zero, hL0]
          map_add' := fun y₁ y₂ => AddMonoidHom.ext fun z => by
            change kgConvHom G X (kgConvHom G X (mkHom x) (mkHom (y₁ + y₂))) (mkHom z) = _
            rw [mkHom.map_add, (kgConvHom G X (mkHom x)).map_add, hLa]; rfl }
      map_zero' := AddMonoidHom.ext fun y => AddMonoidHom.ext fun z => by
        change kgConvHom G X (kgConvHom G X (mkHom 0) (mkHom y)) (mkHom z) = 0
        rw [mkHom.map_zero, hL0, hL0]
      map_add' := fun x₁ x₂ => AddMonoidHom.ext fun y => AddMonoidHom.ext fun z => by
        change kgConvHom G X (kgConvHom G X (mkHom (x₁ + x₂)) (mkHom y)) (mkHom z) = _
        rw [mkHom.map_add, hLa, hLa]; rfl }
  let mulR : FreeAbelianGroup (Quotient (bundleSetoid G (X × X))) →+
      FreeAbelianGroup (Quotient (bundleSetoid G (X × X))) →+
      FreeAbelianGroup (Quotient (bundleSetoid G (X × X))) →+ KGGroup G (X × X) :=
    { toFun := fun x =>
        { toFun := fun y => (kgConvHom G X (mkHom x)).comp ((kgConvHom G X (mkHom y)).comp mkHom)
          map_zero' := AddMonoidHom.ext fun z => by
            change kgConvHom G X (mkHom x) (kgConvHom G X (mkHom 0) (mkHom z)) = 0
            rw [mkHom.map_zero, hL0, (kgConvHom G X (mkHom x)).map_zero]
          map_add' := fun y₁ y₂ => AddMonoidHom.ext fun z => by
            change kgConvHom G X (mkHom x) (kgConvHom G X (mkHom (y₁ + y₂)) (mkHom z)) = _
            rw [mkHom.map_add, hLa, (kgConvHom G X (mkHom x)).map_add]; rfl }
      map_zero' := AddMonoidHom.ext fun y => AddMonoidHom.ext fun z => by
        change kgConvHom G X (mkHom 0) (kgConvHom G X (mkHom y) (mkHom z)) = 0
        rw [mkHom.map_zero, hL0]
      map_add' := fun x₁ x₂ => AddMonoidHom.ext fun y => AddMonoidHom.ext fun z => by
        change kgConvHom G X (mkHom (x₁ + x₂)) (kgConvHom G X (mkHom y) (mkHom z)) = _
        rw [mkHom.map_add, hLa]; rfl }
  have hLR : mulL = mulR :=
    freeAbGrp_ext fun q₁ =>
      freeAbGrp_ext fun q₂ =>
        freeAbGrp_ext fun q₃ =>
          Quotient.inductionOn₃ q₁ q₂ q₃ fun U V W => honBundle U V W
  exact DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun hLR fa) fb) fc

/-- Linear equivalence `(PLift P → ℂ) ≃ₗ[ℂ] ℂ` when `P` holds. -/
private def pliftFunTrueEquiv {P : Prop} (h : P) : (PLift P → ℂ) ≃ₗ[ℂ] ℂ where
  toFun k := k ⟨h⟩
  invFun c _ := c
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma kgConv_one_mul_and_mul_one {G X : Type} [Group G] [Fintype G] [Fintype X]
    [MulAction G X] (a : KGGroup G (X × X)) :
    kgConvHom G X (KGGroup.classOf (EquivBundle.diagonal G X)) a = a ∧
      kgConvHom G X a (KGGroup.classOf (EquivBundle.diagonal G X)) = a := by
  classical
  have hone_left : ∀ V : EquivBundle G (X × X),
      KGGroup.classOf ((EquivBundle.diagonal G X).conv V) = KGGroup.classOf V := fun V => by
    let eL : ∀ p : X × X,
        ((EquivBundle.diagonal G X).fiber (p.1, p.1) ⊗[ℂ] V.fiber (p.1, p.2)) ≃ₗ[ℂ]
          V.fiber p := fun p =>
      (TensorProduct.congr (pliftFunTrueEquiv (rfl : p.1 = p.1))
        (LinearEquiv.refl ℂ (V.fiber p))).trans
        (TensorProduct.lid ℂ (V.fiber p))
    refine kgGroup_classOf_equiv
      { app := fun p =>
          { toFun := fun f => eL p (f p.1)
            invFun := fun v y => if h : p.1 = y then
                depLinearCast
                  (fun z => (EquivBundle.diagonal G X).fiber (p.1, z) ⊗[ℂ] V.fiber (z, p.2)) h
                  ((eL p).symm v)
              else 0
            left_inv := fun f => funext fun y => by
              dsimp only
              by_cases h : p.1 = y
              · cases h; rw [dif_pos rfl]; exact (eL p).symm_apply_apply (f p.1)
              · rw [dif_neg h]
                exact TensorProduct.inductionOn (f y)
                  (fun k _ => by
                    have hk : k = 0 := funext fun ⟨hp⟩ => False.elim (h hp)
                    rw [hk]; simp)
                  (fun _ _ h₁ h₂ => by rw [← h₁, ← h₂, add_zero])
            right_inv := fun v => by
              dsimp only; rw [dif_pos rfl]; exact (eL p).apply_symm_apply v
            map_add' := fun f₁ f₂ => map_add (eL p) (f₁ p.1) (f₂ p.1)
            map_smul' := fun c f => map_smul (eL p) c (f p.1) }
        comm := fun g p q hpq f => by
          have hp1 : g • p.1 = q.1 := (Prod.mk.inj hpq).1
          have hp2 : g • p.2 = q.2 := (Prod.mk.inj hpq).2
          have hy : g⁻¹ • q.1 = p.1 := inv_smul_eq_iff.mpr hp1.symm
          have hstep : ∀ (y : X) (hy' : y = p.1) (hyq : g • y = q.1),
              eL q (TensorProduct.map
                ((EquivBundle.diagonal G X).transport g (p.1, y) (q.1, q.1) (Prod.ext hp1 hyq))
                (V.transport g (y, p.2) q (Prod.ext hyq hp2)) (f y)) =
              V.transport g p q hpq (eL p (f p.1)) := by
            rintro _ rfl hyq
            refine TensorProduct.inductionOn (f p.1)
              (fun k v => ?_)
              (fun _ _ h₁ h₂ => by simp only [map_add, h₁, h₂])
            change k ⟨rfl⟩ • V.transport g (p.1, p.2) q _ v =
              V.transport g p q hpq (k ⟨rfl⟩ • v)
            exact (map_smul (V.transport g p q hpq) (k ⟨rfl⟩) v).symm
          exact hstep (g⁻¹ • q.1) hy (smul_inv_smul g q.1) }
  have hone_right : ∀ V : EquivBundle G (X × X),
      KGGroup.classOf (V.conv (EquivBundle.diagonal G X)) = KGGroup.classOf V := fun V => by
    let eR : ∀ p : X × X,
        (V.fiber (p.1, p.2) ⊗[ℂ] (EquivBundle.diagonal G X).fiber (p.2, p.2)) ≃ₗ[ℂ]
          V.fiber p := fun p =>
      (TensorProduct.congr (LinearEquiv.refl ℂ (V.fiber p))
        (pliftFunTrueEquiv (rfl : p.2 = p.2))).trans
        (TensorProduct.rid ℂ (V.fiber p))
    refine kgGroup_classOf_equiv
      { app := fun p =>
          { toFun := fun f => eR p (f p.2)
            invFun := fun v y => if h : p.2 = y then
                depLinearCast
                  (fun z => V.fiber (p.1, z) ⊗[ℂ] (EquivBundle.diagonal G X).fiber (z, p.2)) h
                  ((eR p).symm v)
              else 0
            left_inv := fun f => funext fun y => by
              dsimp only
              by_cases h : p.2 = y
              · cases h; rw [dif_pos rfl]; exact (eR p).symm_apply_apply (f p.2)
              · rw [dif_neg h]
                exact TensorProduct.inductionOn (f y)
                  (fun _ k => by
                    have hk : k = 0 := funext fun ⟨hp⟩ => False.elim (h hp.symm)
                    rw [hk]; simp)
                  (fun _ _ h₁ h₂ => by rw [← h₁, ← h₂, add_zero])
            right_inv := fun v => by
              dsimp only; rw [dif_pos rfl]; exact (eR p).apply_symm_apply v
            map_add' := fun f₁ f₂ => map_add (eR p) (f₁ p.2) (f₂ p.2)
            map_smul' := fun c f => map_smul (eR p) c (f p.2) }
        comm := fun g p q hpq f => by
          have hp1 : g • p.1 = q.1 := (Prod.mk.inj hpq).1
          have hp2 : g • p.2 = q.2 := (Prod.mk.inj hpq).2
          have hy : g⁻¹ • q.2 = p.2 := inv_smul_eq_iff.mpr hp2.symm
          have hstep : ∀ (y : X) (hy' : y = p.2) (hyq : g • y = q.2),
              eR q (TensorProduct.map
                (V.transport g (p.1, y) q (Prod.ext hp1 hyq))
                ((EquivBundle.diagonal G X).transport g (y, p.2) (q.2, q.2) (Prod.ext hyq hp2))
                (f y)) =
              V.transport g p q hpq (eR p (f p.2)) := by
            rintro _ rfl hyq
            refine TensorProduct.inductionOn (f p.2)
              (fun v k => ?_)
              (fun _ _ h₁ h₂ => by simp only [map_add, h₁, h₂])
            change k ⟨rfl⟩ • V.transport g (p.1, p.2) q _ v =
              V.transport g p q hpq (k ⟨rfl⟩ • v)
            exact (map_smul (V.transport g p q hpq) (k ⟨rfl⟩) v).symm
          exact hstep (g⁻¹ • q.2) hy (smul_inv_smul g q.2) }
  let mkHom : FreeAbelianGroup (Quotient (bundleSetoid G (X × X))) →+ KGGroup G (X × X) :=
    QuotientAddGroup.mk' (kgRelSubgroup G (X × X))
  refine QuotientAddGroup.induction_on a fun fa => ⟨?_, ?_⟩
  · have hL : (kgConvHom G X (KGGroup.classOf (EquivBundle.diagonal G X))).comp mkHom = mkHom :=
      freeAbGrp_ext fun q => Quotient.inductionOn q hone_left
    exact DFunLike.congr_fun hL fa
  · let rHom : KGGroup G (X × X) →+ KGGroup G (X × X) :=
      { toFun := fun z => kgConvHom G X z (KGGroup.classOf (EquivBundle.diagonal G X))
        map_zero' := by rw [map_zero, AddMonoidHom.zero_apply]
        map_add' := fun _ _ => by rw [map_add, AddMonoidHom.add_apply] }
    have hR : rHom.comp mkHom = mkHom :=
      freeAbGrp_ext fun q => Quotient.inductionOn q hone_right
    exact DFunLike.congr_fun hR fa

/-- The equivariant `K`-theory convolution ring `K_G(X × X)` (G. Lusztig, arXiv:2510.21499,
Section 0.1). -/
def KGRing (G X : Type) [Group G] [Fintype G] [Fintype X] [MulAction G X] :=
  KGGroup G (X × X)

noncomputable instance kgRingAddCommGroup (G X : Type) [Group G] [Fintype G] [Fintype X]
    [MulAction G X] : AddCommGroup (KGRing G X) :=
  kgGroupAddCommGroup G (X × X)

/-- Convolution ring structure on `K_G(X × X)` with `[V] * [W] = [V ⋆ W]` and `1 = [1_X]`. -/
theorem kgRing_laws (G X : Type) [Group G] [Fintype G] [Fintype X] [MulAction G X] :
    ∃ (mul : KGRing G X → KGRing G X → KGRing G X),
      (∀ V W : EquivBundle G (X × X),
        mul (KGGroup.classOf V) (KGGroup.classOf W) = KGGroup.classOf (V.conv W)) ∧
      (∀ a b c, mul (mul a b) c = mul a (mul b c)) ∧
      (∀ a, mul (KGGroup.classOf (EquivBundle.diagonal G X)) a = a) ∧
      (∀ a, mul a (KGGroup.classOf (EquivBundle.diagonal G X)) = a) ∧
      (∀ a b c, mul a (b + c) = mul a b + mul a c) ∧
      (∀ a b c, mul (a + b) c = mul a c + mul b c) ∧
      (∀ a, mul 0 a = 0) ∧
      (∀ a, mul a 0 = 0) :=
  ⟨fun a b => kgConvHom G X a b,
    fun _ _ => rfl,
    fun a b c => kgConv_assoc a b c,
    fun a => (kgConv_one_mul_and_mul_one a).1,
    fun a => (kgConv_one_mul_and_mul_one a).2,
    fun a b c => map_add (kgConvHom G X a) b c,
    fun a b c => DFunLike.congr_fun (map_add (kgConvHom G X) a b) c,
    fun a => DFunLike.congr_fun (map_zero (kgConvHom G X)) a,
    fun a => map_zero (kgConvHom G X a)⟩

/-- Explicit convolution multiplication `K_G(X × X) × K_G(X × X) → K_G(X × X)`. -/
noncomputable def KGRing.convMul {G X : Type} [Group G] [Fintype G] [Fintype X] [MulAction G X]
    (a b : KGRing G X) : KGRing G X :=
  (Classical.indefiniteDescription _ (kgRing_laws G X)).1 a b

noncomputable instance kgRingRing (G X : Type) [Group G] [Fintype G] [Fintype X]
    [MulAction G X] : Ring (KGRing G X) :=
  let h := (Classical.indefiniteDescription _ (kgRing_laws G X)).2
  { kgRingAddCommGroup G X with
    mul := KGRing.convMul
    one := KGGroup.classOf (EquivBundle.diagonal G X)
    mul_assoc := h.2.1
    one_mul := h.2.2.1
    mul_one := h.2.2.2.1
    left_distrib := h.2.2.2.2.1
    right_distrib := h.2.2.2.2.2.1
    zero_mul := h.2.2.2.2.2.2.1
    mul_zero := h.2.2.2.2.2.2.2 }

/-- The Grothendieck class `[V] ∈ K_G(X × X)` of a `G`-equivariant bundle `V` on `X × X`. -/
def KGRing.classOf {G X : Type} [Group G] [Fintype G] [Fintype X] [MulAction G X]
    (V : EquivBundle G (X × X)) : KGRing G X :=
  KGGroup.classOf V

/-- In `K_G(X × X)`, multiplication of bundle classes agrees with bundle convolution:
`[V] * [W] = [V ⋆ W]`. -/
theorem KGRing.classOf_mul {G X : Type} [Group G] [Fintype G] [Fintype X] [MulAction G X]
    (V W : EquivBundle G (X × X)) :
    KGRing.classOf V * KGRing.classOf W = KGRing.classOf (V.conv W) :=
  (Classical.indefiniteDescription _ (kgRing_laws G X)).2.1 V W

/-- The complexified equivariant `K`-theory convolution algebra `ℂ ⊗_ℤ K_G(X × X)` (denoted
`K_G(X²)` in G. Lusztig, arXiv:2510.21499, Section 0.1). -/
abbrev KGAlgebra (G X : Type) [Group G] [Fintype G] [Fintype X] [MulAction G X] :=
  TensorProduct ℤ ℂ (KGRing G X)

/-- The element `1 ⊗ [V] ∈ ℂ ⊗_ℤ K_G(X × X)` attached to a `G`-equivariant complex vector bundle
`V` on `X × X`. -/
noncomputable def KGAlgebra.classOf {G X : Type} [Group G] [Fintype G] [Fintype X]
    [MulAction G X] (V : EquivBundle G (X × X)) : KGAlgebra G X :=
  (1 : ℂ) ⊗ₜ[ℤ] KGRing.classOf V

/-- Lusztig's canonical basis set `0.1(a)` of `ℂ ⊗_ℤ K_G(X × X)`: the elements `1 ⊗ [V]` where `V`
ranges over all irreducible `G`-equivariant complex vector bundles on `X × X`. -/
def canonicalBasisSet (G X : Type) [Group G] [Fintype G] [Fintype X] [MulAction G X] :
    Set (KGAlgebra G X) :=
  {t | ∃ V : EquivBundle G (X × X), V.IsIrreducible ∧ t = KGAlgebra.classOf V}

/-- Positivity of a module `M` over a `ℂ`-algebra `A` relative to a distinguished subset `B ⊆ A`
(in the exact sense of G. Lusztig, arXiv:2510.21499, Sections 0.2 and 7.2): `M` admits a finite
`ℂ`-basis in which every `t ∈ B` acts by a matrix whose entries all belong to `ℝ_{≥ 0}`. -/
def IsPositiveModule (A : Type*) [Ring A] [Algebra ℂ A] (B : Set A)
    (M : Type*) [AddCommGroup M] [Module ℂ M] [Module A M] [IsScalarTower ℂ A M] : Prop :=
  ∃ (n : ℕ) (b : Module.Basis (Fin n) ℂ M),
    ∀ t ∈ B, ∀ i j : Fin n, ∃ r : ℝ, 0 ≤ r ∧ (b.repr (t • b j)) i = (r : ℂ)

/-- Strengthened integral positivity of a module `M` over a `ℂ`-algebra `A` relative to `B ⊆ A`:
`M` admits a finite `ℂ`-basis in which every `t ∈ B` acts by a matrix whose entries all belong to
`ℕ = ℤ_{≥ 0}`. -/
def IsIntegrallyPositiveModule (A : Type*) [Ring A] [Algebra ℂ A] (B : Set A)
    (M : Type*) [AddCommGroup M] [Module ℂ M] [Module A M] [IsScalarTower ℂ A M] : Prop :=
  ∃ (n : ℕ) (b : Module.Basis (Fin n) ℂ M),
    ∀ t ∈ B, ∀ i j : Fin n, ∃ m : ℕ, (b.repr (t • b j)) i = (m : ℂ)

/-- Integral positivity implies positivity (and reproduces the `LinearMap.toMatrix` formulation
with entries in `ℝ_{≥ 0}`). -/
theorem IsIntegrallyPositiveModule.isPositiveModule {A : Type*} [Ring A] [Algebra ℂ A]
    {B : Set A} {M : Type*} [AddCommGroup M] [Module ℂ M] [Module A M] [IsScalarTower ℂ A M]
    (h : IsIntegrallyPositiveModule A B M) : IsPositiveModule A B M := by
  rcases h with ⟨n, b, hb⟩
  refine ⟨n, b, fun t ht i j => ?_⟩
  rcases hb t ht i j with ⟨m, hm⟩
  exact ⟨(m : ℝ), Nat.cast_nonneg m, hm.trans (Complex.ofReal_natCast m).symm⟩

/-- Equivalence of `IsPositiveModule` with explicit nonnegativity of all entries of
`LinearMap.toMatrix b b (Algebra.lsmul ℂ ℂ M t)`. -/
theorem isPositiveModule_iff_toMatrix (A : Type*) [Ring A] [Algebra ℂ A] (B : Set A)
    (M : Type*) [AddCommGroup M] [Module ℂ M] [Module A M] [IsScalarTower ℂ A M] :
    IsPositiveModule A B M ↔
      ∃ (n : ℕ) (b : Module.Basis (Fin n) ℂ M),
        ∀ t ∈ B, ∀ i j : Fin n, ∃ r : ℝ, 0 ≤ r ∧
          LinearMap.toMatrix b b (DistribSMul.toLinearMap ℂ M t) i j = (r : ℂ) :=
  ⟨fun ⟨n, b, hb⟩ => ⟨n, b, fun t ht i j => by
      simpa only [LinearMap.toMatrix_apply, DistribSMul.toLinearMap_apply] using hb t ht i j⟩,
    fun ⟨n, b, hb⟩ => ⟨n, b, fun t ht i j => by
      simpa only [LinearMap.toMatrix_apply, DistribSMul.toLinearMap_apply] using hb t ht i j⟩⟩

/-! ### Section 3. Complexified `K_G(X × X)` and Its Simple Modules `V_{a, ρ}` -/

lemma kgGroupEquivFun_classOf_rep {G Y : Type} [Group G] [Fintype G] [Fintype Y]
    [MulAction G Y] [DecidableEq (IrredBundleClass G Y)] (b b₀ : IrredBundleClass G Y) :
    kgGroupEquivFun G Y (KGGroup.classOf b.rep) b₀ = if b₀ = b then 1 else 0 := by
  let f : IrredBundleClass G Y → ℤ := fun c => if c = b then 1 else 0
  have hsymm : (kgGroupEquivFun G Y).symm f = KGGroup.classOf b.rep := by
    change ∑ c : IrredBundleClass G Y, f c • KGGroup.classOf c.rep = KGGroup.classOf b.rep
    rw [Finset.sum_eq_single b]
    · simp [f]
    · intro c _ hcb; simp [f, hcb]
    · intro hb; exact False.elim (hb (Finset.mem_univ b))
  rw [← hsymm, (kgGroupEquivFun G Y).apply_symm_apply]

private lemma kgGroupEquivFun_classOf {G Y : Type} [Group G] [Fintype G] [Fintype Y]
    [MulAction G Y] (V : EquivBundle G Y) (b : IrredBundleClass G Y) :
    kgGroupEquivFun G Y (KGGroup.classOf V) b = (b.multiplicity V : ℤ) := rfl

noncomputable instance kgAlgebraComplex (G X : Type) [Group G] [Fintype G] [Fintype X]
    [MulAction G X] : Algebra ℂ (KGAlgebra G X) := inferInstance
/-- Canonical `ℂ`-linear equivalence `ℂ ⊗_ℤ K_G(Y) ≃ₗ[ℂ] (IrredBundleClass G Y → ℂ)`. -/
noncomputable def kgTensorEquivFun (G Y : Type) [Group G] [Fintype G] [Fintype Y]
    [MulAction G Y] : TensorProduct ℤ ℂ (KGGroup G Y) ≃ₗ[ℂ] (IrredBundleClass G Y → ℂ) := by
  classical
  let bil : ℂ →ₗ[ℤ] KGGroup G Y →ₗ[ℤ] (IrredBundleClass G Y → ℂ) :=
    { toFun := fun c =>
        { toFun := fun x b => c * (kgGroupEquivFun G Y x b : ℂ)
          map_add' := fun x₁ x₂ => funext fun b => by
            simp only [map_add, Pi.add_apply, Int.cast_add, mul_add]
          map_smul' := fun n x => funext fun b => by
            simp only [map_zsmul, Pi.smul_apply, smul_eq_mul, Int.cast_mul, RingHom.id_apply]
            change c * ((n : ℂ) * (kgGroupEquivFun G Y x b : ℂ)) =
              n • (c * (kgGroupEquivFun G Y x b : ℂ))
            rw [zsmul_eq_mul]; ring }
      map_add' := fun c₁ c₂ => LinearMap.ext fun x => funext fun b => add_mul c₁ c₂ _
      map_smul' := fun n c => LinearMap.ext fun x => funext fun b => by
        change (n • c) * (kgGroupEquivFun G Y x b : ℂ) =
          n • (c * (kgGroupEquivFun G Y x b : ℂ))
        simp only [zsmul_eq_mul, mul_assoc] }
  let fwdZ : TensorProduct ℤ ℂ (KGGroup G Y) →ₗ[ℤ] (IrredBundleClass G Y → ℂ) :=
    TensorProduct.lift bil
  let fwd : TensorProduct ℤ ℂ (KGGroup G Y) →ₗ[ℂ] (IrredBundleClass G Y → ℂ) :=
    { toFun := fwdZ
      map_add' := fwdZ.map_add
      map_smul' := fun a t => by
        refine TensorProduct.inductionOn t (fun c x => ?_) (fun u v hu hv => by
          rw [smul_add, map_add, hu, hv, map_add, smul_add])
        funext b
        change (a * c) * (kgGroupEquivFun G Y x b : ℂ) =
          a * (c * (kgGroupEquivFun G Y x b : ℂ))
        exact mul_assoc a c _ }
  let inv : (IrredBundleClass G Y → ℂ) →ₗ[ℂ] TensorProduct ℤ ℂ (KGGroup G Y) :=
    { toFun := fun f => ∑ b : IrredBundleClass G Y, f b ⊗ₜ[ℤ] KGGroup.classOf b.rep
      map_add' := fun f₁ f₂ => by
        simp only [Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun a f => by
        dsimp only [Pi.smul_apply, RingHom.id_apply]
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun b _ => (TensorProduct.smul_tmul' a (f b) _).symm }
  refine
    { toFun := fwd
      invFun := inv
      left_inv := fun t => by
        refine TensorProduct.inductionOn t (fun c x => ?_)
          (fun u v hu hv => by simp only [map_add, hu, hv])
        have hx : x = ∑ b : IrredBundleClass G Y,
            (kgGroupEquivFun G Y x b) • KGGroup.classOf b.rep :=
          ((kgGroupEquivFun G Y).symm_apply_apply x).symm
        change ∑ b : IrredBundleClass G Y,
          (c * (kgGroupEquivFun G Y x b : ℂ)) ⊗ₜ[ℤ] KGGroup.classOf b.rep = c ⊗ₜ[ℤ] x
        conv_rhs => rw [hx]
        rw [TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
        congr 1
        rw [zsmul_eq_mul, mul_comm]
      right_inv := fun f => funext fun b₀ => by
        simp only [fwd, inv, LinearMap.coe_mk, AddHom.coe_mk, map_sum, Finset.sum_apply]
        have hterm : ∀ b : IrredBundleClass G Y,
            fwdZ (f b ⊗ₜ[ℤ] KGGroup.classOf b.rep) b₀ = if b₀ = b then f b else 0 := fun b => by
          change f b * (kgGroupEquivFun G Y (KGGroup.classOf b.rep) b₀ : ℂ) = _
          rw [kgGroupEquivFun_classOf_rep b b₀]
          by_cases h : b₀ = b <;> simp [h]
        simp_rw [hterm]
        rw [Finset.sum_eq_single b₀]
        · simp
        · intro b _ hb; simp [hb.symm]
        · intro hb; exact False.elim (hb (Finset.mem_univ b₀))
      map_add' := fwd.map_add
      map_smul' := fwd.map_smul }

/-- The canonical `ℂ`-basis `{1 ⊗ [b.rep] : b ∈ B_G(Y)}` of `ℂ ⊗_ℤ K_G(Y)`. -/
noncomputable def kgTensorBasis (G Y : Type) [Group G] [Fintype G] [Fintype Y]
    [MulAction G Y] : Module.Basis (IrredBundleClass G Y) ℂ (TensorProduct ℤ ℂ (KGGroup G Y)) :=
  (Pi.basisFun ℂ (IrredBundleClass G Y)).map (kgTensorEquivFun G Y).symm

lemma kgTensorBasis_apply {G Y : Type} [Group G] [Fintype G] [Fintype Y] [MulAction G Y]
    (b : IrredBundleClass G Y) :
    kgTensorBasis G Y b = (1 : ℂ) ⊗ₜ[ℤ] KGGroup.classOf b.rep := by
  classical
  change ∑ c : IrredBundleClass G Y,
      (Pi.basisFun ℂ (IrredBundleClass G Y) b c) ⊗ₜ[ℤ] KGGroup.classOf c.rep = _
  rw [Finset.sum_eq_single b]
  · simp [Pi.basisFun_apply]
  · intro c _ hcb; simp [Pi.basisFun_apply, hcb]
  · intro hb; exact False.elim (hb (Finset.mem_univ b))

private lemma kgTensorBasis_repr_classOf {G Y : Type} [Group G] [Fintype G] [Fintype Y]
    [MulAction G Y] (V : EquivBundle G Y) (b : IrredBundleClass G Y) :
    (kgTensorBasis G Y).repr ((1 : ℂ) ⊗ₜ[ℤ] KGGroup.classOf V) b = (b.multiplicity V : ℂ) := by
  change (1 : ℂ) * (kgGroupEquivFun G Y (KGGroup.classOf V) b : ℂ) = (b.multiplicity V : ℂ)
  rw [one_mul, kgGroupEquivFun_classOf, Int.cast_natCast]

/-- Explicit finite-dimensionality of `KGAlgebra G X = ℂ ⊗_ℤ K_G(X × X)`. -/
noncomputable instance kgAlgebraFinite (G X : Type) [Group G] [Fintype G] [Fintype X]
    [MulAction G X] : Module.Finite ℂ (KGAlgebra G X) :=
  Module.Finite.equiv (kgTensorEquivFun G (X × X)).symm

/-- Universal `ℂ`-algebra extension `(K_G(X × X) →+* A) → (KGAlgebra G X →ₐ[ℂ] A)`. -/
private noncomputable def kgAlgebraLift {G X : Type} [Group G] [Fintype G] [Fintype X]
    [MulAction G X] {A : Type*} [Ring A] [Algebra ℂ A] (φ : KGRing G X →+* A) :
    KGAlgebra G X →ₐ[ℂ] A := by
  let bil : ℂ →ₗ[ℤ] KGRing G X →ₗ[ℤ] A :=
    { toFun := fun c =>
        { toFun := fun r => c • φ r
          map_add' := fun r₁ r₂ => by rw [map_add, smul_add]
          map_smul' := fun n r => by
            change c • φ (n • r) = n • (c • φ r)
            rw [map_zsmul, smul_comm] }
      map_add' := fun c₁ c₂ => LinearMap.ext fun r => add_smul c₁ c₂ (φ r)
      map_smul' := fun n c => LinearMap.ext fun r => smul_assoc n c (φ r) }
  let L : KGAlgebra G X →ₗ[ℤ] A := TensorProduct.lift bil
  refine
    { toFun := L
      map_one' := by
        change (1 : ℂ) • φ 1 = 1
        rw [map_one, one_smul]
      map_mul' := fun t₁ t₂ => by
        refine TensorProduct.inductionOn t₁ (fun c₁ r₁ => ?_)
          (fun u₁ v₁ hu₁ hv₁ => by rw [add_mul, map_add, hu₁, hv₁, map_add, add_mul])
        refine TensorProduct.inductionOn t₂ (fun c₂ r₂ => ?_)
          (fun u₂ v₂ hu₂ hv₂ => by rw [mul_add, map_add, hu₂, hv₂, map_add, mul_add])
        rw [Algebra.TensorProduct.tmul_mul_tmul]
        change (c₁ * c₂) • φ (r₁ * r₂) = (c₁ • φ r₁) * (c₂ • φ r₂)
        rw [map_mul, smul_mul_smul_comm]
      map_zero' := L.map_zero
      map_add' := L.map_add
      commutes' := fun c => by
        change c • φ 1 = algebraMap ℂ A c
        rw [map_one, Algebra.algebraMap_eq_smul_one] }

/-- The centralizer subgroup `Z_G(a) = {g ∈ G | a * g = g * a}` of an element `a ∈ G`. -/
def Centralizer (G : Type*) [Group G] (a : G) : Subgroup G :=
  Subgroup.centralizer ({a} : Set G)

noncomputable instance centralizerFintype (G : Type*) [Group G] [Fintype G] (a : G) :
    Fintype ↥(Centralizer G a) :=
  @Fintype.ofFinite ↥(Centralizer G a) inferInstance

private lemma mem_centralizer_elem {G : Type*} [Group G] {a g : G} :
    g ∈ Centralizer G a ↔ a * g = g * a := by
  simp [Centralizer, Subgroup.mem_centralizer_iff]

/-- The fixed-point subset `X^a = {x ∈ X | a • x = x}` of a `G`-set `X` under `a ∈ G`. -/
abbrev FixedPt (X : Type*) {G : Type*} [Group G] [MulAction G X] (a : G) : Type _ :=
  {x : X // a • x = x}

noncomputable instance fixedPtFintype (X : Type*) {G : Type*} [Group G] [Fintype X]
    [MulAction G X] (a : G) : Fintype (FixedPt X a) :=
  let dec : DecidablePred (fun x : X => a • x = x) := Classical.decPred _
  @Subtype.fintype X (fun x => a • x = x) dec inferInstance

theorem cfpa_mem (G X : Type*) [Group G] [MulAction G X] (a : G) (k : ↥(Centralizer G a))
    (x : FixedPt X a) : a • (k.1 • x.1) = k.1 • x.1 :=
  (mul_smul a k.1 x.1).symm.trans ((congrArg (· • x.1) (Subgroup.mem_centralizer_iff.mp k.2 a rfl))
    |>.trans ((mul_smul k.1 a x.1).trans (congrArg (k.1 • ·) x.2)))
theorem cfpa_one (G X : Type*) [Group G] [MulAction G X] (a : G) (x : FixedPt X a) :
    (⟨(1 : ↥(Centralizer G a)).1 • x.1, cfpa_mem G X a 1 x⟩ : FixedPt X a) = x := Subtype.ext (one_smul G x.1)
theorem cfpa_mul (G X : Type*) [Group G] [MulAction G X] (a : G) (k₁ k₂ : ↥(Centralizer G a))
    (x : FixedPt X a) : (⟨(k₁ * k₂).1 • x.1, cfpa_mem G X a (k₁ * k₂) x⟩ : FixedPt X a) =
      ⟨k₁.1 • (k₂.1 • x.1), cfpa_mem G X a k₁ ⟨k₂.1 • x.1, cfpa_mem G X a k₂ x⟩⟩ := Subtype.ext (mul_smul k₁.1 k₂.1 x.1)
instance centralizerFixedPtAction (G X : Type*) [instG : Group G] [instA : MulAction G X] (a : G) : @MulAction ↥(Centralizer G a) (FixedPt X a) (Subgroup.toGroup (Centralizer G a)).toMonoid := @MulAction.mk ↥(Centralizer G a) (FixedPt X a) (Subgroup.toGroup (Centralizer G a)).toMonoid (@SemigroupAction.mk ↥(Centralizer G a) (FixedPt X a) (Subgroup.toGroup (Centralizer G a)).toSemigroup (@SMul.mk ↥(Centralizer G a) (FixedPt X a) fun k x => @Subtype.mk X (fun y => @HSMul.hSMul G X X (@instHSMul G X instA.toSMul) a y = y) (@HSMul.hSMul G X X (@instHSMul G X instA.toSMul) k.1 x.1) (@cfpa_mem G X instG instA a k x)) (@cfpa_mul G X instG instA a)) (@cfpa_one G X instG instA a)

/-- Linearized complex permutation representation `ℂ[S]` of a finite group `K` on a finite `K`-set
`S`, with `(k • f)(s) = f(k⁻¹ • s)`. -/
def permRep (K : Type*) (S : Type) [Group K] [Fintype S] [MulAction K S] : ComplexRep K where
  space := S → ℂ
  instAddCommGroup := inferInstance
  instModule := inferInstance
  instFinite := inferInstance
  rho :=
    { toFun := fun k =>
        { toFun := fun f s => f (k⁻¹ • s)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_one' := LinearMap.ext fun f => funext fun s =>
        congrArg f ((congrArg (· • s) inv_one).trans (one_smul K s))
      map_mul' := fun k₁ k₂ => LinearMap.ext fun f => funext fun s =>
        congrArg f ((congrArg (· • s) (mul_inv_rev k₁ k₂)).trans (mul_smul k₂⁻¹ k₁⁻¹ s)) }

private lemma permRep_character {K : Type*} {S : Type} [Group K] [Fintype S] [MulAction K S]
    [DecidableEq S] (k : K) :
    (permRep K S).character k = ((Finset.univ.filter fun s : S => k • s = s).card : ℂ) := by
  let fk : (S → ℂ) →ₗ[ℂ] (S → ℂ) :=
    { toFun := fun f s => f (k⁻¹ • s), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  change LinearMap.trace ℂ (S → ℂ) fk = _
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ S)]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Pi.basisFun_apply,
    Pi.basisFun_repr]
  have hterm : ∀ s : S, fk (Pi.single s 1) s = if k • s = s then (1 : ℂ) else 0 := fun s => by
    change (Pi.single s (1 : ℂ) : S → ℂ) (k⁻¹ • s) = _
    have hiff : k⁻¹ • s = s ↔ k • s = s := by
      rw [inv_smul_eq_iff, eq_comm]
    by_cases h : k • s = s
    · rw [if_pos h, hiff.mpr h, Pi.single_eq_same]
    · have hne : k⁻¹ • s ≠ s := fun he => h (hiff.mp he)
      rw [if_neg h, Pi.single_eq_of_ne hne]
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- The permutation representation `ℂ[X^a]` of `Z_G(a)` on fixed points `X^a`. -/
noncomputable def fixedPermRep (G : Type*) (X : Type) [Group G] [Fintype X]
    [MulAction G X] (a : G) :
    ComplexRep ↥(Centralizer G a) :=
  permRep ↥(Centralizer G a) (FixedPt X a)

/-- Multiplicativity of trace on tensor products of linear endomorphisms over `ℂ`. -/
private lemma trace_tensorMap {M N : Type*} [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M]
    [AddCommGroup N] [Module ℂ N] [Module.Finite ℂ N] (f : M →ₗ[ℂ] M) (g : N →ₗ[ℂ] N) :
    LinearMap.trace ℂ (M ⊗[ℂ] N) (TensorProduct.map f g) =
      LinearMap.trace ℂ M f * LinearMap.trace ℂ N g := by
  classical
  let bM := Module.Free.chooseBasis ℂ M
  let bN := Module.Free.chooseBasis ℂ N
  let bMN := bM.tensorProduct bN
  rw [LinearMap.trace_eq_matrix_trace ℂ bMN, LinearMap.trace_eq_matrix_trace ℂ bM,
    LinearMap.trace_eq_matrix_trace ℂ bN]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [LinearMap.toMatrix_apply, bMN, Module.Basis.tensorProduct_apply,
    TensorProduct.map_tmul, Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, mul_comm]

/-- Cyclicity of trace `tr(f ∘ g) = tr(g ∘ f)` for finite-dimensional `ℂ`-linear maps. -/
private lemma trace_comp_comm {M N : Type*} [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M]
    [AddCommGroup N] [Module ℂ N] [Module.Finite ℂ N] (f : M →ₗ[ℂ] N) (g : N →ₗ[ℂ] M) :
    LinearMap.trace ℂ N (f.comp g) = LinearMap.trace ℂ M (g.comp f) := by
  classical
  let bM := Module.Free.chooseBasis ℂ M
  let bN := Module.Free.chooseBasis ℂ N
  rw [LinearMap.trace_eq_matrix_trace ℂ bN, LinearMap.trace_eq_matrix_trace ℂ bM,
    LinearMap.toMatrix_comp bN bM bN f g, LinearMap.toMatrix_comp bM bN bM g f,
    Matrix.trace_mul_comm]

/-- Trace of a coordinate-permuting linear endomorphism on a finite product `∀ i : ι, M i`: only
fixed indices `σ i = i` contribute. -/
private lemma trace_shiftedPi {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ι → Type*)
    [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)] [∀ i, Module.Finite ℂ (M i)]
    (σ : ι → ι) (L : ∀ i : ι, M (σ i) →ₗ[ℂ] M i) :
    LinearMap.trace ℂ (∀ i : ι, M i)
      { toFun := fun f i => L i (f (σ i))
        map_add' := fun f₁ f₂ => funext fun i => map_add (L i) (f₁ (σ i)) (f₂ (σ i))
        map_smul' := fun c f => funext fun i => map_smul (L i) c (f (σ i)) } =
      ∑ i : ι, if h : σ i = i then
        LinearMap.trace ℂ (M i) ((L i).comp (depLinearCast M h.symm).toLinearMap)
      else 0 := by
  let T : (∀ i : ι, M i) →ₗ[ℂ] (∀ i : ι, M i) :=
    { toFun := fun f i => L i (f (σ i))
      map_add' := fun f₁ f₂ => funext fun i => map_add (L i) (f₁ (σ i)) (f₂ (σ i))
      map_smul' := fun c f => funext fun i => map_smul (L i) c (f (σ i)) }
  have hT : T = ∑ i : ι,
      (LinearMap.single ℂ M i).comp ((L i).comp (LinearMap.proj (σ i))) := by
    refine LinearMap.ext fun f => funext fun i => ?_
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply, LinearMap.coe_comp,
      Function.comp_apply, LinearMap.proj_apply, Finset.sum_apply, LinearMap.single_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; exact Pi.single_eq_of_ne' hki _
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  change LinearMap.trace ℂ (∀ i : ι, M i) T = _
  rw [hT, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [trace_comp_comm (LinearMap.single ℂ M i) ((L i).comp (LinearMap.proj (σ i))),
    LinearMap.comp_assoc]
  by_cases h : σ i = i
  · rw [dif_pos h]; congr 2
    have hst : ∀ (j : ι) (hj : j = i),
        (LinearMap.proj j : (∀ k, M k) →ₗ[ℂ] M j).comp (LinearMap.single ℂ M i) =
          (depLinearCast M hj.symm).toLinearMap := by
      rintro _ rfl; ext v; exact Pi.single_eq_same _ v
    exact hst (σ i) h
  · rw [dif_neg h]
    have h0 : ((LinearMap.proj (σ i) : (∀ k, M k) →ₗ[ℂ] M (σ i)).comp
        (LinearMap.single ℂ M i)) = 0 := by
      ext v; exact Pi.single_eq_of_ne h v
    rw [h0, LinearMap.comp_zero, map_zero]

lemma fiberTrace_conj {G Y : Type*} [Group G] [MulAction G Y] [DecidableEq Y]
    (V : EquivBundle G Y) (g a : G) (y : Y) :
    V.fiberTrace a (g • y) = V.fiberTrace (g⁻¹ * a * g) y := by
  unfold EquivBundle.fiberTrace
  have hiff : a • (g • y) = g • y ↔ (g⁻¹ * a * g) • y = y := by
    rw [mul_smul, mul_smul, inv_smul_eq_iff]
  by_cases h : (g⁻¹ * a * g) • y = y
  · have hg : a • (g • y) = g • y := hiff.mpr h
    rw [dif_pos hg, dif_pos h]
    let e : V.fiber y ≃ₗ[ℂ] V.fiber (g • y) :=
      { toFun := V.transport g y (g • y) rfl
        invFun := V.transport g⁻¹ (g • y) y (inv_smul_smul g y)
        left_inv := fun v => by
          have hc := LinearMap.congr_fun
            (V.transport_mul g⁻¹ g y (g • y) y rfl (inv_smul_smul g y)) v
          dsimp only [LinearMap.coe_comp, Function.comp_apply] at hc
          rw [hc]
          have h1 : ∀ hp : (g⁻¹ * g) • y = y, V.transport (g⁻¹ * g) y y hp v = v := by
            rw [inv_mul_cancel g]
            intro hp; exact LinearMap.congr_fun (V.transport_one y) v
          exact h1 _
        right_inv := fun w => by
          have hc := LinearMap.congr_fun
            (V.transport_mul g g⁻¹ (g • y) y (g • y) (inv_smul_smul g y) rfl) w
          dsimp only [LinearMap.coe_comp, Function.comp_apply] at hc
          rw [hc]
          have h1 : ∀ hp : (g * g⁻¹) • (g • y) = g • y,
              V.transport (g * g⁻¹) (g • y) (g • y) hp w = w := by
            rw [mul_inv_cancel g]
            intro hp; exact LinearMap.congr_fun (V.transport_one (g • y)) w
          exact h1 _
        map_add' := map_add _
        map_smul' := map_smul _ }
    have hconj : e.symm.toLinearMap.comp ((V.transport a (g • y) (g • y) hg).comp e.toLinearMap) =
        V.transport (g⁻¹ * a * g) y y h := by
      ext v
      change V.transport g⁻¹ (g • y) y (inv_smul_smul g y)
        (V.transport a (g • y) (g • y) hg (V.transport g y (g • y) rfl v)) = _
      have h1 := LinearMap.congr_fun (V.transport_mul a g y (g • y) (g • y) rfl hg) v
      dsimp only [LinearMap.coe_comp, Function.comp_apply] at h1
      rw [h1]
      have h2 := LinearMap.congr_fun
        (V.transport_mul g⁻¹ (a * g) y (g • y) y ((mul_smul a g y).trans hg)
          (inv_smul_smul g y)) v
      dsimp only [LinearMap.coe_comp, Function.comp_apply] at h2
      rw [h2]
      have hassoc : g⁻¹ * (a * g) = g⁻¹ * a * g := (mul_assoc g⁻¹ a g).symm
      revert h
      rw [← hassoc]
      intro _; rfl
    rw [← hconj, ← LinearMap.comp_assoc, trace_comp_comm, ← LinearMap.comp_assoc]
    have hid : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext e.apply_symm_apply
    rw [hid, LinearMap.id_comp]
  · rw [dif_neg (mt hiff.mp h), dif_neg h]

private lemma fiberTrace_equiv {G Y : Type*} [Group G] [MulAction G Y] [DecidableEq Y]
    {V W : EquivBundle G Y} (e : EquivBundleEquiv V W) (a : G) (y : Y) :
    V.fiberTrace a y = W.fiberTrace a y := by
  unfold EquivBundle.fiberTrace
  by_cases h : a • y = y
  · rw [dif_pos h, dif_pos h]
    have hc : W.transport a y y h =
        (e.app y).toLinearMap.comp ((V.transport a y y h).comp (e.app y).symm.toLinearMap) := by
      ext w
      exact ((e.comm a y y h ((e.app y).symm w)).trans
        (congrArg (W.transport a y y h) ((e.app y).apply_symm_apply w))).symm
    rw [hc, trace_comp_comm, LinearMap.comp_assoc]
    have hid : (e.app y).symm.toLinearMap.comp (e.app y).toLinearMap = LinearMap.id :=
      LinearMap.ext (e.app y).symm_apply_apply
    rw [hid, LinearMap.comp_id]
  · rw [dif_neg h, dif_neg h]

private lemma fiberTrace_directSum {G Y : Type*} [Group G] [MulAction G Y] [DecidableEq Y]
    (V W : EquivBundle G Y) (a : G) (y : Y) :
    (V.directSum W).fiberTrace a y = V.fiberTrace a y + W.fiberTrace a y := by
  unfold EquivBundle.fiberTrace
  by_cases h : a • y = y
  · rw [dif_pos h, dif_pos h, dif_pos h]
    change LinearMap.trace ℂ (V.fiber y × W.fiber y)
      (LinearMap.prodMap (V.transport a y y h) (W.transport a y y h)) = _
    let inl := LinearMap.inl ℂ (V.fiber y) (W.fiber y)
    let inr := LinearMap.inr ℂ (V.fiber y) (W.fiber y)
    let fst := LinearMap.fst ℂ (V.fiber y) (W.fiber y)
    let snd := LinearMap.snd ℂ (V.fiber y) (W.fiber y)
    have hdecomp : LinearMap.prodMap (V.transport a y y h) (W.transport a y y h) =
        inl.comp ((V.transport a y y h).comp fst) +
        inr.comp ((W.transport a y y h).comp snd) := by
      ext v <;> simp [inl, inr, fst, snd]
    have h1 : fst.comp inl = LinearMap.id := by ext; rfl
    have h2 : snd.comp inr = LinearMap.id := by ext; rfl
    rw [hdecomp, map_add, trace_comp_comm inl _, trace_comp_comm inr _,
      LinearMap.comp_assoc, LinearMap.comp_assoc, h1, h2, LinearMap.comp_id, LinearMap.comp_id]
  · simp [h]

private lemma fiberTrace_diagonal {G X : Type*} [Group G] [MulAction G X] [DecidableEq X]
    (a : G) (x z : FixedPt X a) :
    (EquivBundle.diagonal G X).fiberTrace a (x.1, z.1) = if x.1 = z.1 then 1 else 0 := by
  have hp : a • (x.1, z.1) = (x.1, z.1) := Prod.ext x.2 z.2
  unfold EquivBundle.fiberTrace
  rw [dif_pos hp]
  by_cases hxz : x.1 = z.1
  · rw [if_pos hxz]
    let e := pliftFunTrueEquiv hxz
    have hid : (EquivBundle.diagonal G X).transport a (x.1, z.1) (x.1, z.1) hp = LinearMap.id :=
      LinearMap.ext fun f => funext fun _ => rfl
    rw [hid]
    have hfr : Module.finrank ℂ ((EquivBundle.diagonal G X).fiber (x.1, z.1)) = 1 :=
      e.finrank_eq.trans (Module.finrank_self ℂ)
    rw [LinearMap.trace_id, hfr, Nat.cast_one]
  · rw [if_neg hxz]
    have h0 : (EquivBundle.diagonal G X).transport a (x.1, z.1) (x.1, z.1) hp = 0 :=
      LinearMap.ext fun f => funext fun hp' => False.elim (hxz hp'.down)
    rw [h0, map_zero]

private lemma fiberTrace_conv {G : Type*} {X : Type} [Group G] [Fintype X] [MulAction G X]
    [DecidableEq X] (V W : EquivBundle G (X × X)) (a : G) (x z : FixedPt X a) :
    (V.conv W).fiberTrace a (x.1, z.1) =
      ∑ y : FixedPt X a, V.fiberTrace a (x.1, y.1) * W.fiberTrace a (y.1, z.1) := by
  have hp : a • (x.1, z.1) = (x.1, z.1) := Prod.ext x.2 z.2
  unfold EquivBundle.fiberTrace
  rw [dif_pos hp]
  let M : X → Type := fun y => V.fiber (x.1, y) ⊗[ℂ] W.fiber (y, z.1)
  let L : ∀ y : X, M (a⁻¹ • y) →ₗ[ℂ] M y := fun y =>
    TensorProduct.map
      (V.transport a (x.1, a⁻¹ • y) (x.1, y) (Prod.ext x.2 (smul_inv_smul a y)))
      (W.transport a (a⁻¹ • y, z.1) (y, z.1) (Prod.ext (smul_inv_smul a y) z.2))
  have htr := trace_shiftedPi M (fun y => a⁻¹ • y) L
  refine htr.trans ?_
  have hterm : ∀ y : X,
      (if h : a⁻¹ • y = y then
        LinearMap.trace ℂ (M y) ((L y).comp (depLinearCast M h.symm).toLinearMap)
      else 0) =
      if hy : a • y = y then
        LinearMap.trace ℂ (V.fiber (x.1, y)) (V.transport a (x.1, y) (x.1, y) (Prod.ext x.2 hy)) *
        LinearMap.trace ℂ (W.fiber (y, z.1)) (W.transport a (y, z.1) (y, z.1) (Prod.ext hy z.2))
      else 0 := by
    intro y
    have hiff : a⁻¹ • y = y ↔ a • y = y := by rw [inv_smul_eq_iff, eq_comm]
    by_cases hy : a • y = y
    · have hinv : a⁻¹ • y = y := hiff.mpr hy
      rw [dif_pos hinv, dif_pos hy]
      have hcomp : (L y).comp (depLinearCast M hinv.symm).toLinearMap =
          TensorProduct.map
            (V.transport a (x.1, y) (x.1, y) (Prod.ext x.2 hy))
            (W.transport a (y, z.1) (y, z.1) (Prod.ext hy z.2)) := by
        have hst : ∀ (u : X) (hu : u = y) (hp : a • u = y),
            (TensorProduct.map
              (V.transport a (x.1, u) (x.1, y) (Prod.ext x.2 hp))
              (W.transport a (u, z.1) (y, z.1) (Prod.ext hp z.2))).comp
              (depLinearCast M hu.symm).toLinearMap =
            TensorProduct.map
              (V.transport a (x.1, y) (x.1, y) (Prod.ext x.2 hy))
              (W.transport a (y, z.1) (y, z.1) (Prod.ext hy z.2)) := by
          rintro _ rfl _; rfl
        exact hst (a⁻¹ • y) hinv (smul_inv_smul a y)
      rw [hcomp, trace_tensorMap]
    · rw [dif_neg (mt hiff.mp hy), dif_neg hy]
  simp_rw [hterm]
  symm
  refine (Finset.sum_congr rfl fun y _ => by
    rw [dif_pos (Prod.ext x.2 y.2), dif_pos (Prod.ext y.2 z.2)]).trans ?_
  symm
  have hflt : (∑ y : X,
      if hy : a • y = y then
        LinearMap.trace ℂ (V.fiber (x.1, y))
          (V.transport a (x.1, y) (x.1, y) (Prod.ext x.2 hy)) *
        LinearMap.trace ℂ (W.fiber (y, z.1))
          (W.transport a (y, z.1) (y, z.1) (Prod.ext hy z.2))
      else 0) =
      ∑ y ∈ (Finset.univ : Finset (FixedPt X a)),
        LinearMap.trace ℂ (V.fiber (x.1, y.1))
          (V.transport a (x.1, y.1) (x.1, y.1) (Prod.ext x.2 y.2)) *
        LinearMap.trace ℂ (W.fiber (y.1, z.1))
          (W.transport a (y.1, z.1) (y.1, z.1) (Prod.ext y.2 z.2)) := by
    let rhsFn : X → ℂ := fun y =>
      if hy : a • y = y then
        LinearMap.trace ℂ (V.fiber (x.1, y))
          (V.transport a (x.1, y) (x.1, y) (Prod.ext x.2 hy)) *
        LinearMap.trace ℂ (W.fiber (y, z.1))
          (W.transport a (y, z.1) (y, z.1) (Prod.ext hy z.2))
      else 0
    have h1 : (∑ y : X, rhsFn y) =
        ∑ y ∈ Finset.univ.filter (fun y : X => a • y = y), rhsFn y := by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun y _ => by
        by_cases hy : a • y = y <;> simp [rhsFn, hy]
    rw [h1]; symm
    exact Finset.sum_bij (fun (y : FixedPt X a) _ => y.1)
      (fun y _ => Finset.mem_filter.mpr ⟨Finset.mem_univ y.1, y.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun y hy => ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩)
      (fun y _ => by simp only [rhsFn, dif_pos y.2])
  exact hflt

private lemma fiberTrace_convAct {G : Type*} {X : Type} [Group G] [Fintype X] [MulAction G X]
    [DecidableEq X] (H : Subgroup G) (V : EquivBundle G (X × X)) (F : EquivBundle ↥H X)
    (a : ↥H) (x : X) (hx : a.1 • x = x) :
    (V.convAct H F).fiberTrace a x =
      ∑ y : X, V.fiberTrace a.1 (x, y) * F.fiberTrace a y := by
  have hxH : a • x = x := hx
  unfold EquivBundle.fiberTrace
  rw [dif_pos hxH]
  let M : X → Type := fun y => V.fiber (x, y) ⊗[ℂ] F.fiber y
  let L : ∀ y : X, M (a⁻¹ • y) →ₗ[ℂ] M y := fun y =>
    TensorProduct.map
      (V.transport a.1 (x, a⁻¹ • y) (x, y) (Prod.ext hx (smul_inv_smul a y)))
      (F.transport a (a⁻¹ • y) y (smul_inv_smul a y))
  refine (trace_shiftedPi M (fun y => a⁻¹ • y) L).trans ?_
  refine Finset.sum_congr rfl fun y _ => ?_
  have hiff : a⁻¹ • y = y ↔ a.1 • y = y := by
    change a.1⁻¹ • y = y ↔ a.1 • y = y
    rw [inv_smul_eq_iff, eq_comm]
  by_cases hy : a.1 • y = y
  · have hinv : a⁻¹ • y = y := hiff.mpr hy
    have hyH : a • y = y := hy
    rw [dif_pos hinv, dif_pos (Prod.ext hx hy), dif_pos hyH]
    have hcomp : (L y).comp (depLinearCast M hinv.symm).toLinearMap =
        TensorProduct.map
          (V.transport a.1 (x, y) (x, y) (Prod.ext hx hy))
          (F.transport a y y hyH) := by
      have hst : ∀ (u : X) (hu : u = y) (hpG : a.1 • u = y) (hpH : a • u = y),
          (TensorProduct.map
            (V.transport a.1 (x, u) (x, y) (Prod.ext hx hpG))
            (F.transport a u y hpH)).comp
            (depLinearCast M hu.symm).toLinearMap =
          TensorProduct.map
            (V.transport a.1 (x, y) (x, y) (Prod.ext hx hy))
            (F.transport a y y hyH) := by
        rintro _ rfl _ _; rfl
      exact hst (a⁻¹ • y) hinv (smul_inv_smul a y) (smul_inv_smul a y)
    rw [hcomp, trace_tensorMap]
  · have hyH : ¬(a • y = y) := hy
    rw [dif_neg (mt hiff.mp hy), dif_neg hyH, mul_zero]

/-- Fixed-point convolution operator of a bundle `V` on `ℂ[X^a]`, landing in `End_{Z_G(a)}(ℂ[X^a])`.
-/
private noncomputable def bundleSliceEnd {G X : Type} [Group G] [Fintype X] [MulAction G X]
    (a : G) (V : EquivBundle G (X × X)) :
    ↥(centralizerEndSubalgebra (fixedPermRep G X a)) := by
  classical
  refine ⟨
    { toFun := fun f x => ∑ y : FixedPt X a, V.fiberTrace a (x.1, y.1) * f y
      map_add' := fun f₁ f₂ => funext fun x => by
        change (∑ y : FixedPt X a, V.fiberTrace a (x.1, y.1) * (f₁ y + f₂ y)) = _
        simp_rw [mul_add]; exact Finset.sum_add_distrib
      map_smul' := fun c f => funext fun x => by
        change (∑ y : FixedPt X a, V.fiberTrace a (x.1, y.1) * (c * f y)) =
          c * ∑ y : FixedPt X a, V.fiberTrace a (x.1, y.1) * f y
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring },
    fun k => LinearMap.ext fun f => funext fun x => ?_⟩
  change ∑ y : FixedPt X a, V.fiberTrace a (x.1, y.1) * f (k⁻¹ • y) =
    ∑ u : FixedPt X a, V.fiberTrace a ((k⁻¹ • x).1, u.1) * f u
  let e : FixedPt X a ≃ FixedPt X a := MulAction.toPerm k
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h1 : k⁻¹ • e u = u := inv_smul_smul k u
  rw [h1]
  congr 1
  have hpair : (x.1, (e u).1) = k.1 • (k.1⁻¹ • x.1, u.1) :=
    Prod.ext (smul_inv_smul k.1 x.1).symm rfl
  have hconj : k.1⁻¹ * a * k.1 = a := by
    have hk : a * k.1 = k.1 * a := mem_centralizer_elem.mp k.2
    rw [mul_assoc, hk, ← mul_assoc, inv_mul_cancel, one_mul]
  rw [hpair, fiberTrace_conj, hconj]
  rfl

/-- Fixed-point slice ring homomorphism `K_G(X × X) →+* End_{Z_G(a)}(ℂ[X^a])`. -/
private noncomputable def sliceRingHom (G X : Type) [Group G] [Fintype G] [Fintype X]
    [MulAction G X] (a : G) :
    KGRing G X →+* ↥(centralizerEndSubalgebra (fixedPermRep G X a)) := by
  classical
  let freeHom : FreeAbelianGroup (Quotient (bundleSetoid G (X × X))) →+
      ↥(centralizerEndSubalgebra (fixedPermRep G X a)) :=
    FreeAbelianGroup.lift fun q =>
      Quotient.liftOn q (bundleSliceEnd a) fun V W ⟨e⟩ => by
        apply Subtype.ext; refine LinearMap.ext fun f => funext fun x => ?_
        exact Finset.sum_congr rfl fun y _ => by rw [fiberTrace_equiv e]
  have hkill : kgRelSubgroup G (X × X) ≤ freeHom.ker := by
    unfold kgRelSubgroup; rw [AddSubgroup.closure_le]
    rintro _ ⟨V, U, W, hses, rfl⟩
    rcases bundle_shortExact_splits hses with ⟨e⟩
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, map_sub]
    apply Subtype.ext; refine LinearMap.ext fun f => funext fun x => ?_
    simp only [freeHom, FreeAbelianGroup.lift_apply_of]
    change (bundleSliceEnd a U).1 f x - (bundleSliceEnd a V).1 f x -
      (bundleSliceEnd a W).1 f x = 0
    have heq : (bundleSliceEnd a U).1 f x =
        (bundleSliceEnd a V).1 f x + (bundleSliceEnd a W).1 f x := by
      change (∑ y : FixedPt X a, U.fiberTrace a (x.1, y.1) * f y) =
        (∑ y : FixedPt X a, V.fiberTrace a (x.1, y.1) * f y) +
        (∑ y : FixedPt X a, W.fiberTrace a (x.1, y.1) * f y)
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => by
        rw [fiberTrace_equiv e, fiberTrace_directSum, add_mul]
    rw [heq]; ring
  let addHom : KGRing G X →+ ↥(centralizerEndSubalgebra (fixedPermRep G X a)) :=
    QuotientAddGroup.lift (kgRelSubgroup G (X × X)) freeHom hkill
  refine
    { toFun := addHom
      map_zero' := addHom.map_zero
      map_add' := addHom.map_add
      map_one' := by
        have hadd_cls : ∀ V : EquivBundle G (X × X),
            addHom (KGRing.classOf V) = bundleSliceEnd a V := fun V =>
          FreeAbelianGroup.lift_apply_of _ (Quotient.mk (bundleSetoid G (X × X)) V)
        have hone : addHom (KGRing.classOf (EquivBundle.diagonal G X)) =
            bundleSliceEnd a (EquivBundle.diagonal G X) := hadd_cls _
        change addHom (KGRing.classOf (EquivBundle.diagonal G X)) = 1
        rw [hone]; apply Subtype.ext; refine LinearMap.ext fun f => funext fun x => ?_
        dsimp only [bundleSliceEnd]; change _ = f x
        have hterm : ∀ y : FixedPt X a,
            (EquivBundle.diagonal G X).fiberTrace a (x.1, y.1) * f y =
              if x = y then f y else 0 := fun y => by
          have hd : (EquivBundle.diagonal G X).fiberTrace a (x.1, y.1) =
              if x = y then 1 else 0 := by
            refine (fiberTrace_diagonal a x y).trans ?_
            by_cases hxy : x = y
            · rw [if_pos (congrArg Subtype.val hxy), if_pos hxy]
            · rw [if_neg (fun he => hxy (Subtype.ext he)), if_neg hxy]
          rw [hd]
          by_cases h : x = y <;> simp [h]
        refine (Finset.sum_congr rfl fun y _ => hterm y).trans ?_
        rw [Finset.sum_eq_single x]
        · simp
        · intro y _ hy; simp [hy.symm]
        · intro hx; exact False.elim (hx (Finset.mem_univ x))
      map_mul' := fun r₁ r₂ => by
        let mkHom : FreeAbelianGroup (Quotient (bundleSetoid G (X × X))) →+ KGRing G X :=
          QuotientAddGroup.mk' (kgRelSubgroup G (X × X))
        have hclass : ∀ V W : EquivBundle G (X × X),
            addHom (KGRing.classOf V * KGRing.classOf W) =
              addHom (KGRing.classOf V) * addHom (KGRing.classOf W) := fun V W => by
          rw [KGRing.classOf_mul]
          apply Subtype.ext; refine LinearMap.ext fun f => funext fun x => ?_
          have hadd_cls : ∀ U : EquivBundle G (X × X),
              addHom (KGRing.classOf U) = bundleSliceEnd a U := fun U =>
            FreeAbelianGroup.lift_apply_of _ (Quotient.mk (bundleSetoid G (X × X)) U)
          rw [hadd_cls, hadd_cls, hadd_cls]
          dsimp only [Subalgebra.coe_mul, Module.End.mul_apply, bundleSliceEnd]
          have hfc : ∀ z : FixedPt X a,
              (V.conv W).fiberTrace a (x.1, z.1) =
                ∑ y : FixedPt X a, V.fiberTrace a (x.1, y.1) * W.fiberTrace a (y.1, z.1) :=
            fun z => by convert fiberTrace_conv V W a x z
          refine (Finset.sum_congr rfl fun z _ => by rw [hfc z, Finset.sum_mul]).trans ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          simp_rw [mul_assoc]; exact (Finset.mul_sum _ _ _).symm
        refine QuotientAddGroup.induction_on r₁ fun f₁ =>
          QuotientAddGroup.induction_on r₂ fun f₂ => ?_
        have h1 : ∀ V : EquivBundle G (X × X),
            addHom (KGRing.classOf V * mkHom f₂) =
              addHom (KGRing.classOf V) * addHom (mkHom f₂) := fun V => by
          let lhs : KGRing G X →+ ↥(centralizerEndSubalgebra (fixedPermRep G X a)) :=
            addHom.comp (AddMonoidHom.mulLeft (KGRing.classOf V))
          let rhs : KGRing G X →+ ↥(centralizerEndSubalgebra (fixedPermRep G X a)) :=
            (AddMonoidHom.mulLeft (addHom (KGRing.classOf V))).comp addHom
          have he : lhs.comp mkHom = rhs.comp mkHom :=
            freeAbGrp_ext fun q => Quotient.inductionOn q fun W => hclass V W
          exact DFunLike.congr_fun he f₂
        let lhs' : KGRing G X →+ ↥(centralizerEndSubalgebra (fixedPermRep G X a)) :=
          addHom.comp (AddMonoidHom.mulRight (mkHom f₂))
        let rhs' : KGRing G X →+ ↥(centralizerEndSubalgebra (fixedPermRep G X a)) :=
          (AddMonoidHom.mulRight (addHom (mkHom f₂))).comp addHom
        have he' : lhs'.comp mkHom = rhs'.comp mkHom :=
          freeAbGrp_ext fun q => Quotient.inductionOn q h1
        exact DFunLike.congr_fun he' f₁ }

theorem sliceAlgHom_exists (G X : Type) [Group G] [Fintype G] [Fintype X] [MulAction G X]
    [DecidableEq X] (a : G) :
    ∃ φ : KGAlgebra G X →ₐ[ℂ] ↥(centralizerEndSubalgebra (fixedPermRep G X a)),
      ∀ (V : EquivBundle G (X × X)) (f : FixedPt X a → ℂ) (x : FixedPt X a),
        (φ (KGAlgebra.classOf V)).1 f x =
          ∑ y : FixedPt X a, V.fiberTrace a (x.1, y.1) * f y := by
  refine ⟨kgAlgebraLift (sliceRingHom G X a), fun V f x => ?_⟩
  have h1 : kgAlgebraLift (sliceRingHom G X a) (KGAlgebra.classOf V) =
      sliceRingHom G X a (KGRing.classOf V) := one_smul ℂ _
  have h2 : sliceRingHom G X a (KGRing.classOf V) = bundleSliceEnd a V :=
    FreeAbelianGroup.lift_apply_of _ (Quotient.mk (bundleSetoid G (X × X)) V)
  rw [h1, h2]; dsimp only [bundleSliceEnd]
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1
  unfold EquivBundle.fiberTrace
  by_cases h : a • (x.1, y.1) = (x.1, y.1)
  · rw [dif_pos h, dif_pos h]
  · rw [dif_neg h, dif_neg h]

/-- Fixed-point slice `ℂ`-algebra homomorphism `KGAlgebra G X →ₐ[ℂ] End_{Z_G(a)}(ℂ[X^a])` sending
`1 ⊗ [V]` to the kernel operator `f ↦ (x ↦ ∑_{y ∈ X^a} tr(a | V_{x, y}) f(y))`. -/
noncomputable def sliceAlgHom (G X : Type) [Group G] [Fintype G] [Fintype X] [MulAction G X]
    (a : G) : KGAlgebra G X →ₐ[ℂ] ↥(centralizerEndSubalgebra (fixedPermRep G X a)) :=
  let dec : DecidableEq X := Classical.decEq X
  (Classical.indefiniteDescription _ (@sliceAlgHom_exists G X _ _ _ _ dec a)).1

lemma sliceAlgHom_classOf {G X : Type} [Group G] [Fintype G] [Fintype X] [MulAction G X]
    [DecidableEq X] (a : G) (V : EquivBundle G (X × X)) (f : FixedPt X a → ℂ) (x : FixedPt X a) :
    (sliceAlgHom G X a (KGAlgebra.classOf V)).1 f x =
      ∑ y : FixedPt X a, V.fiberTrace a (x.1, y.1) * f y := by
  have h := (Classical.indefiniteDescription _
    (@sliceAlgHom_exists G X _ _ _ _ (Classical.decEq X) a)).2 V f x
  refine h.trans (Finset.sum_congr rfl fun y _ => ?_)
  congr 1
  unfold EquivBundle.fiberTrace
  by_cases hp : a • (x.1, y.1) = (x.1, y.1)
  · rw [dif_pos hp, dif_pos hp]
  · rw [dif_neg hp, dif_neg hp]

/-- Conjugacy equivalence relation on a group `G`: `a ≈ b ↔ ∃ u : G, u * a * u⁻¹ = b`. -/
def conjSetoid (G : Type*) [Group G] : Setoid G where
  r a b := ∃ u : G, u * a * u⁻¹ = b
  iseqv :=
    { refl := fun a => ⟨1, (congrArg (· * (1 : G)⁻¹) (one_mul a)).trans
        ((congrArg (a * ·) inv_one).trans (mul_one a))⟩
      symm := fun {a _} ⟨u, hu⟩ =>
        ⟨u⁻¹, (congrArg (fun t => u⁻¹ * t * u⁻¹⁻¹) hu.symm).trans
          ((congrArg (· * u⁻¹⁻¹)
            ((mul_assoc u⁻¹ (u * a) u⁻¹).symm.trans
              (congrArg (· * u⁻¹)
                ((mul_assoc u⁻¹ u a).symm.trans
                  ((congrArg (· * a) (inv_mul_cancel u)).trans (one_mul a)))))).trans
            ((mul_assoc a u⁻¹ u⁻¹⁻¹).trans
              ((congrArg (a * ·) (mul_inv_cancel u⁻¹)).trans (mul_one a))))⟩
      trans := fun {a _ _} ⟨u, hu⟩ ⟨v, hv⟩ =>
        ⟨v * u,
          (congrArg (· * (v * u)⁻¹) (mul_assoc v u a)).trans
            ((congrArg ((v * (u * a)) * ·) (mul_inv_rev v u)).trans
                ((mul_assoc (v * (u * a)) u⁻¹ v⁻¹).symm.trans
                  ((congrArg (· * v⁻¹)
                    ((mul_assoc v (u * a) u⁻¹).trans
                      (congrArg (v * ·) hu))).trans hv)))⟩ }

/-- Set of conjugacy classes of a group `G`. -/
def ConjClass (G : Type*) [Group G] :=
  Quotient (conjSetoid G)

noncomputable instance conjClassFintype (G : Type*) [Group G] [Fintype G] :
    Fintype (ConjClass G) :=
  @Quotient.fintype G _ (conjSetoid G) (fun _ _ => Classical.propDecidable _)

/-- Canonical representative `c.rep : G` of a conjugacy class `c : ConjClass G`. -/
noncomputable def ConjClass.rep {G : Type*} [Group G] (c : ConjClass G) : G :=
  Quotient.out c

/-- Lusztig's parameter set `M(G) = {(a, ρ)}` of pairs consisting of a conjugacy class `c` in `G`
(with representative `a = c.rep`) and an irreducible complex representation `ρ` of the centralizer
`Z_G(a)` (G. Lusztig, Represent. Theory 23 (2019), Section 0.2; arXiv:2510.21499, Section 0.1). -/
abbrev LusztigPair (G : Type*) [Group G] :=
  Σ c : ConjClass G, IrredRep ↥(Centralizer G c.rep)

noncomputable instance lusztigPairFintype (G : Type*) [Group G] [Fintype G] :
    Fintype (LusztigPair G) :=
  Sigma.instFintype

/-- Underlying vector space of Lusztig's simple `ℂ ⊗_ℤ K_G(X × X)`-module
`V_{a, ρ} = Hom_{Z_G(a)}(ρ, ℂ[X^a])` attached to `p = (c, ρ) ∈ M(G)` (G. Lusztig, arXiv:2510.21499,
Section 0.1). -/
noncomputable abbrev simpleKGModuleSpace (G X : Type) [Group G] [Fintype G] [Fintype X]
    [MulAction G X] (p : LusztigPair G) :=
  ↥(intertwinerSubmodule p.2.rep (fixedPermRep G X p.1.rep))

/-- Action `KGAlgebra G X →ₐ[ℂ] End_ℂ(V_{a, ρ})` of `ℂ ⊗_ℤ K_G(X × X)` on `V_{a, ρ}`. -/
noncomputable def simpleKGAlgHom (G X : Type) [Group G] [Fintype G] [Fintype X] [MulAction G X]
    (p : LusztigPair G) : KGAlgebra G X →ₐ[ℂ] Module.End ℂ (simpleKGModuleSpace G X p) :=
  (postCompEndAlgHom p.2.rep (fixedPermRep G X p.1.rep)).comp (sliceAlgHom G X p.1.rep)

/-- The active subset `M_X(G) ⊆ M(G)` of pairs `p = (a, ρ)` for which `V_{a, ρ} ≠ 0`
(G. Lusztig, arXiv:2510.21499, Section 0.1). -/
def ActiveLusztigPair (G X : Type) [Group G] [Fintype G] [Fintype X] [MulAction G X] :=
  {p : LusztigPair G // Nontrivial (simpleKGModuleSpace G X p)}

noncomputable instance activeLusztigPairFintype (G X : Type) [Group G] [Fintype G] [Fintype X]
    [MulAction G X] : Fintype (ActiveLusztigPair G X) :=
  @Subtype.fintype (LusztigPair G) _ (fun _ => Classical.propDecidable _) inferInstance

/-- The Artin-Wedderburn `ℂ`-algebra homomorphism
`ℂ ⊗_ℤ K_G(X × X) →ₐ[ℂ] ∏_{(a, ρ) ∈ M(G)} End_ℂ(V_{a, ρ})` (Lusztig 1987 / arXiv:2510.21499,
Section 0.1). -/
noncomputable def artinWedderburnHom (G X : Type) [Group G] [Fintype G] [Fintype X]
    [MulAction G X] :
    KGAlgebra G X →ₐ[ℂ] ∀ p : LusztigPair G, Module.End ℂ (simpleKGModuleSpace G X p) :=
  AlgHom.pi (simpleKGAlgHom G X)

/-- Restricted Artin-Wedderburn `ℂ`-algebra homomorphism onto the nonzero blocks `M_X(G)`. -/
noncomputable def artinWedderburnActiveHom (G X : Type) [Group G] [Fintype G] [Fintype X]
    [MulAction G X] :
    KGAlgebra G X →ₐ[ℂ] ∀ p : ActiveLusztigPair G X, Module.End ℂ (simpleKGModuleSpace G X p.1) :=
  AlgHom.pi (fun p : ActiveLusztigPair G X => simpleKGAlgHom G X p.1)

/-- Exact Artin-Wedderburn isomorphism for `ℂ ⊗_ℤ K_G(X × X)`: for every finite group `G` and
finite `G`-set `X`, `artinWedderburnHom G X` is a `ℂ`-algebra isomorphism
`ℂ ⊗_ℤ K_G(X × X) ≅ ∏_{(a, ρ) ∈ M(G)} End_ℂ(V_{a, ρ})`. -/
theorem artinWedderburnHom_bijective (G X : Type) [Group G] [Fintype G] [Fintype X]
    [MulAction G X] : Function.Bijective (artinWedderburnHom G X) := by
  classical
  -- Step 1: Injectivity via orthogonality of irreducible bundle fiber traces.
  have hinj : Function.Injective (artinWedderburnHom G X) := by
    refine fun t₁ t₂ h12 => sub_eq_zero.mp ?_
    let t := t₁ - t₂
    have ht : artinWedderburnHom G X t = 0 :=
      (map_sub (artinWedderburnHom G X) t₁ t₂).trans (h12 ▸ sub_self _)
    change t = 0
    have hslice_rep : ∀ c : ConjClass G, sliceAlgHom G X c.rep t = 0 := fun c => by
      have hbij := (isotypic_end_equiv_and_trace (fixedPermRep G X c.rep)).1
      refine hbij.1 ?_
      funext ρ
      exact congrFun ht ⟨c, ρ⟩
    let bA := kgTensorBasis G (X × X)
    let coef : IrredBundleClass G (X × X) → ℂ := bA.repr t
    have ht_exp : t = ∑ b : IrredBundleClass G (X × X), coef b • KGAlgebra.classOf b.rep := by
      have h := (bA.sum_repr t).symm
      refine h.trans (Finset.sum_congr rfl fun b _ => ?_)
      rw [kgTensorBasis_apply]; rfl
    have hsum_zero : ∀ (a : G) (q : X × X),
        ∑ b : IrredBundleClass G (X × X), coef b * b.rep.fiberTrace a q = 0 := by
      intro a q
      by_cases haq : a • q = q
      · let c : ConjClass G := Quotient.mk (conjSetoid G) a
        have hca : ∃ u : G, u * a * u⁻¹ = c.rep := Quotient.exact (Quotient.out_eq c).symm
        rcases hca with ⟨u, hu⟩
        have ha_eq : u⁻¹ * c.rep * u = a := by
          rw [← hu]; group
        have hqx : c.rep • (u • q.1) = u • q.1 := by
          rw [← mul_smul, ← hu, mul_assoc, mul_assoc, inv_mul_cancel, mul_one, mul_smul,
            (Prod.mk.inj haq).1]
        have hqy : c.rep • (u • q.2) = u • q.2 := by
          rw [← mul_smul, ← hu, mul_assoc, mul_assoc, inv_mul_cancel, mul_one, mul_smul,
            (Prod.mk.inj haq).2]
        let x₀ : FixedPt X c.rep := ⟨u • q.1, hqx⟩
        let y₀ : FixedPt X c.rep := ⟨u • q.2, hqy⟩
        let δ : FixedPt X c.rep → ℂ := fun z => if z = y₀ then 1 else 0
        have hval : (sliceAlgHom G X c.rep t).1 δ x₀ = 0 := by
          rw [hslice_rep c]; rfl
        let evL : KGAlgebra G X →ₗ[ℂ] ℂ :=
          { toFun := fun r => (sliceAlgHom G X c.rep r).1 δ x₀
            map_add' := fun r₁ r₂ => by rw [map_add]; rfl
            map_smul' := fun z r => by rw [map_smul]; rfl }
        have hval' : ∑ b : IrredBundleClass G (X × X),
            coef b * (sliceAlgHom G X c.rep (KGAlgebra.classOf b.rep)).1 δ x₀ = 0 := by
          have hv : evL t = 0 := hval; rw [ht_exp, map_sum] at hv
          refine (Finset.sum_congr rfl fun b _ => ?_).trans hv
          exact (evL.map_smul (coef b) (KGAlgebra.classOf b.rep)).symm
        have hentry : ∀ b : IrredBundleClass G (X × X),
            (sliceAlgHom G X c.rep (KGAlgebra.classOf b.rep)).1 δ x₀ =
              b.rep.fiberTrace a q := fun b => by
          rw [sliceAlgHom_classOf, Finset.sum_eq_single y₀]
          · simp only [δ, if_true, mul_one]
            have hup : (x₀.1, y₀.1) = u • q := rfl
            rw [hup, fiberTrace_conj, ha_eq]
          · intro z _ hz; simp [δ, hz]
          · intro hy; exact False.elim (hy (Finset.mem_univ y₀))
        simp_rw [hentry] at hval'
        exact hval'
      · refine Finset.sum_eq_zero fun b _ => ?_
        unfold EquivBundle.fiberTrace
        rw [dif_neg haq, mul_zero]
    have hcoef_zero : ∀ b₀ : IrredBundleClass G (X × X), coef b₀ = 0 := fun b₀ => by
      have horth : ∀ b : IrredBundleClass G (X × X),
          (Fintype.card G : ℂ)⁻¹ *
            ∑ a : G, ∑ q : X × X, b.rep.fiberTrace a q * b₀.rep.fiberTrace a⁻¹ q =
            if b₀ = b then 1 else 0 := fun b => by
        rw [← finrank_bundleHomSubmodule b₀.rep b.rep]
        have hb₀_irr : b₀.rep.IsIrreducible := (Quotient.out b₀).2
        have hb_irr : b.rep.IsIrreducible := (Quotient.out b).2
        rw [finrank_bundleHom_irred hb₀_irr hb_irr]
        by_cases h : b₀ = b
        · have hne : Nonempty (EquivBundleEquiv b₀.rep b.rep) := by
            subst h; exact ⟨EquivBundleEquiv.refl _⟩
          rw [if_pos hne, if_pos h, Nat.cast_one]
        · have hne : ¬Nonempty (EquivBundleEquiv b₀.rep b.rep) := fun he => h <| by
            rw [← Quotient.out_eq b₀, ← Quotient.out_eq b]
            exact Quotient.sound he
          rw [if_neg hne, if_neg h, Nat.cast_zero]
      have hcalc : coef b₀ =
          (Fintype.card G : ℂ)⁻¹ *
            ∑ a : G, ∑ q : X × X,
              (∑ b : IrredBundleClass G (X × X), coef b * b.rep.fiberTrace a q) *
                b₀.rep.fiberTrace a⁻¹ q := by
        calc
          coef b₀ = ∑ b : IrredBundleClass G (X × X),
              coef b * (if b₀ = b then (1 : ℂ) else 0) := by
            rw [Finset.sum_eq_single b₀]
            · simp
            · intro b _ hb; simp [hb.symm]
            · intro hb; exact False.elim (hb (Finset.mem_univ b₀))
          _ = ∑ b : IrredBundleClass G (X × X),
              coef b * ((Fintype.card G : ℂ)⁻¹ *
                ∑ a : G, ∑ q : X × X, b.rep.fiberTrace a q * b₀.rep.fiberTrace a⁻¹ q) := by
            simp_rw [horth]
          _ = (Fintype.card G : ℂ)⁻¹ *
              ∑ a : G, ∑ q : X × X,
                (∑ b : IrredBundleClass G (X × X), coef b * b.rep.fiberTrace a q) *
                  b₀.rep.fiberTrace a⁻¹ q := by
            have hp1 : ∀ b : IrredBundleClass G (X × X),
                coef b * ((Fintype.card G : ℂ)⁻¹ *
                  ∑ a : G, ∑ q : X × X, b.rep.fiberTrace a q * b₀.rep.fiberTrace a⁻¹ q) =
                (Fintype.card G : ℂ)⁻¹ * ∑ a : G, ∑ q : X × X,
                  coef b * b.rep.fiberTrace a q * b₀.rep.fiberTrace a⁻¹ q := fun b => by
              rw [← mul_assoc, mul_comm (coef b), mul_assoc, Finset.mul_sum]
              congr 1; refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring
            simp_rw [hp1, ← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun q _ => (Finset.sum_mul _ _ _).symm
      rw [hcalc]
      simp_rw [hsum_zero, zero_mul, Finset.sum_const_zero, mul_zero]
    rw [ht_exp]
    exact Finset.sum_eq_zero fun b _ => by rw [hcoef_zero b, zero_smul]
  -- Step 2: Equal `ℂ`-dimension via commuting quadruple count `{(a, z, x, y)}`.
  let quadCard : ℕ :=
    (Finset.univ.filter fun t : (G × G) × (X × X) =>
      t.1.1 * t.1.2 = t.1.2 * t.1.1 ∧ t.1.1 • t.2 = t.2 ∧ t.1.2 • t.2 = t.2).card
  have hLHS : Fintype.card G * Module.finrank ℂ (KGAlgebra G X) = quadCard := by
    have hfr : Module.finrank ℂ (KGAlgebra G X) =
        Fintype.card (IrredBundleClass G (X × X)) :=
      Module.finrank_eq_card_basis (kgTensorBasis G (X × X))
    rw [hfr, ← Fintype.card_of_bijective (orbitIrredToBundle_bijective (G := G) (X := X × X)),
      Fintype.card_sigma, Finset.mul_sum]
    let stabComm : X × X → ℕ := fun q =>
      (Finset.univ.filter fun az : G × G =>
        az.1 * az.2 = az.2 * az.1 ∧ az.1 • q = q ∧ az.2 • q = q).card
    have hstab_card : ∀ q : X × X,
        Fintype.card (IrredRep ↥(MulAction.stabilizer G q)) *
          Fintype.card ↥(MulAction.stabilizer G q) = stabComm q := fun q => by
      rw [card_irredRep_mul_card]
      let K := MulAction.stabilizer G q
      refine Finset.card_bij (fun p _ => (p.1.1, p.2.1))
        (fun p hp => by
          have hc : p.1.1 * p.2.1 = p.2.1 * p.1.1 :=
            congrArg Subtype.val (Finset.mem_filter.mp hp).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, p.1.2, p.2.2⟩)
        (fun p₁ _ p₂ _ h => Prod.ext (Subtype.ext (Prod.mk.inj h).1)
          (Subtype.ext (Prod.mk.inj h).2))
        (fun az haz => by
          rcases (Finset.mem_filter.mp haz).2 with ⟨hc, h1, h2⟩
          exact ⟨(⟨az.1, h1⟩, ⟨az.2, h2⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext hc⟩, rfl⟩)
    have hstab_conj : ∀ (g : G) (q : X × X), stabComm (g • q) = stabComm q := fun g q =>
      Finset.card_bij (fun az _ => (g⁻¹ * az.1 * g, g⁻¹ * az.2 * g))
        (fun az haz => by
          rcases (Finset.mem_filter.mp haz).2 with ⟨hc, h1, h2⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
          · calc
              g⁻¹ * az.1 * g * (g⁻¹ * az.2 * g) = g⁻¹ * (az.1 * az.2) * g := by group
              _ = g⁻¹ * (az.2 * az.1) * g := by rw [hc]
              _ = g⁻¹ * az.2 * g * (g⁻¹ * az.1 * g) := by group
          · rw [mul_smul, mul_smul, inv_smul_eq_iff, h1]
          · rw [mul_smul, mul_smul, inv_smul_eq_iff, h2])
        (fun az₁ _ az₂ _ h => by
          have h1 : g * (g⁻¹ * az₁.1 * g) * g⁻¹ = g * (g⁻¹ * az₂.1 * g) * g⁻¹ := by
            rw [(Prod.mk.inj h).1]
          have h2 : g * (g⁻¹ * az₁.2 * g) * g⁻¹ = g * (g⁻¹ * az₂.2 * g) * g⁻¹ := by
            rw [(Prod.mk.inj h).2]
          have hgrp : ∀ x y : G, x * (x⁻¹ * y * x) * x⁻¹ = y := fun _ _ => by group
          exact Prod.ext ((hgrp g az₁.1).symm.trans (h1.trans (hgrp g az₂.1)))
            ((hgrp g az₁.2).symm.trans (h2.trans (hgrp g az₂.2))))
        (fun az haz => by
          rcases (Finset.mem_filter.mp haz).2 with ⟨hc, h1, h2⟩
          refine ⟨(g * az.1 * g⁻¹, g * az.2 * g⁻¹),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, by ext <;> group⟩
          · calc
              g * az.1 * g⁻¹ * (g * az.2 * g⁻¹) = g * (az.1 * az.2) * g⁻¹ := by group
              _ = g * (az.2 * az.1) * g⁻¹ := by rw [hc]
              _ = g * az.2 * g⁻¹ * (g * az.1 * g⁻¹) := by group
          · rw [mul_smul, mul_smul, inv_smul_smul, h1]
          · rw [mul_smul, mul_smul, inv_smul_smul, h2])
    have horb_term : ∀ ω : MulAction.orbitRel.Quotient G (X × X),
        Fintype.card G * Fintype.card (IrredRep ↥(MulAction.stabilizer G ω.out)) =
          ∑ q ∈ Finset.univ.filter (fun q : X × X =>
              Quotient.mk (MulAction.orbitRel G (X × X)) q = ω), stabComm q := by
      intro ω
      let Sω := Finset.univ.filter fun q : X × X =>
        Quotient.mk (MulAction.orbitRel G (X × X)) q = ω
      have hconst : ∀ q ∈ Sω, stabComm q = stabComm ω.out := fun q hq => by
        have hrel : MulAction.orbitRel G (X × X) q ω.out :=
          Quotient.exact ((Finset.mem_filter.mp hq).2.trans (Quotient.out_eq ω).symm)
        rcases hrel with ⟨g, hg⟩
        rw [← hg]; exact hstab_conj g ω.out
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
      have hG_eq : Fintype.card G =
          Sω.card * Fintype.card ↥(MulAction.stabilizer G ω.out) := by
        have hfib : (Finset.univ : Finset G).card =
            ∑ q ∈ Sω, (Finset.univ.filter fun g : G => g • ω.out = q).card := by
          refine Finset.card_eq_sum_card_fiberwise fun g _ =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have h1 : Quotient.mk (MulAction.orbitRel G (X × X)) (g • ω.out) =
              Quotient.mk (MulAction.orbitRel G (X × X)) ω.out := Quotient.sound ⟨g, rfl⟩
          exact h1.trans (Quotient.out_eq ω)
        have hfcard : ∀ q ∈ Sω, (Finset.univ.filter fun g : G => g • ω.out = q).card =
            Fintype.card ↥(MulAction.stabilizer G ω.out) := fun q hq => by
          have hrel : MulAction.orbitRel G (X × X) q ω.out :=
            Quotient.exact ((Finset.mem_filter.mp hq).2.trans (Quotient.out_eq ω).symm)
          rcases hrel with ⟨g₀, hg₀⟩
          rw [← Finset.card_univ]
          refine Finset.card_bij (fun g hg =>
              ⟨g₀⁻¹ * g, by
                have hg' : g • ω.out = q := (Finset.mem_filter.mp hg).2
                have hg₀' : g₀ • ω.out = q := hg₀
                change (g₀⁻¹ * g) • ω.out = ω.out
                rw [mul_smul, hg', inv_smul_eq_iff, hg₀']⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun g₁ _ g₂ _ h => mul_left_cancel (congrArg Subtype.val h))
            (fun s _ => ⟨g₀ * s.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have hs : s.1 • ω.out = ω.out := s.2
              have hg₀' : g₀ • ω.out = q := hg₀
              change (g₀ * s.1) • ω.out = q; rw [mul_smul, hs, hg₀']⟩,
              Subtype.ext (inv_mul_cancel_left g₀ s.1)⟩)
        rw [← Finset.card_univ, hfib, Finset.sum_congr rfl hfcard, Finset.sum_const, smul_eq_mul]
      rw [hG_eq, mul_assoc, mul_comm (Fintype.card ↥(MulAction.stabilizer G ω.out)),
        hstab_card ω.out]
    simp_rw [horb_term]
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
    simp only [quadCard, stabComm, Finset.card_filter]
    rw [Finset.sum_comm]
    exact (Fintype.sum_prod_type fun t : (G × G) × (X × X) =>
      if t.1.1 * t.1.2 = t.1.2 * t.1.1 ∧ t.1.1 • t.2 = t.2 ∧ t.1.2 • t.2 = t.2
      then 1 else 0).symm
  have hRHS : Fintype.card G *
      Module.finrank ℂ (∀ p : LusztigPair G, Module.End ℂ (simpleKGModuleSpace G X p)) =
      quadCard := by
    let sliceComm : G → ℕ := fun a =>
      (Finset.univ.filter fun zq : G × (X × X) =>
        a * zq.1 = zq.1 * a ∧ a • zq.2 = zq.2 ∧ zq.1 • zq.2 = zq.2).card
    have hslice_dim : ∀ a : G,
        Fintype.card ↥(Centralizer G a) *
          Module.finrank ℂ ↥(centralizerEndSubalgebra (fixedPermRep G X a)) =
          sliceComm a := fun a => by
      have hchar : ((Fintype.card ↥(Centralizer G a) *
          Module.finrank ℂ ↥(intertwinerSubmodule (fixedPermRep G X a)
            (fixedPermRep G X a)) : ℕ) : ℂ) =
          ∑ z : ↥(Centralizer G a),
            (fixedPermRep G X a).character z * (fixedPermRep G X a).character z⁻¹ := by
        rw [Nat.cast_mul, finrank_intertwinerSubmodule, ← mul_assoc,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]
      have hterm : ∀ z : ↥(Centralizer G a),
          (fixedPermRep G X a).character z * (fixedPermRep G X a).character z⁻¹ =
            (((Finset.univ.filter fun x : FixedPt X a => z • x = x).card *
              (Finset.univ.filter fun y : FixedPt X a => z • y = y).card : ℕ) : ℂ) := fun z => by
        simp only [fixedPermRep, permRep_character, Nat.cast_mul]
        congr 3
        refine Finset.filter_congr fun y _ => ?_
        rw [inv_smul_eq_iff, eq_comm]
      simp_rw [hterm] at hchar
      rw [← Nat.cast_sum] at hchar
      have hnat : Fintype.card ↥(Centralizer G a) *
          Module.finrank ℂ ↥(centralizerEndSubalgebra (fixedPermRep G X a)) =
          ∑ z : ↥(Centralizer G a),
            (Finset.univ.filter fun x : FixedPt X a => z • x = x).card *
              (Finset.univ.filter fun y : FixedPt X a => z • y = y).card :=
        Nat.cast_inj.mp hchar
      rw [hnat]
      have hsum_eq : (∑ z : ↥(Centralizer G a),
          (Finset.univ.filter fun x : FixedPt X a => z • x = x).card *
            (Finset.univ.filter fun y : FixedPt X a => z • y = y).card) =
          (Finset.univ.filter fun t : ↥(Centralizer G a) × (FixedPt X a × FixedPt X a) =>
            t.1 • t.2.1 = t.2.1 ∧ t.1 • t.2.2 = t.2.2).card := by
        symm; rw [Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun z _ => ?_
        symm; rw [Finset.card_filter, Finset.sum_mul, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hx : z • x = x <;> by_cases hy : z • y = y <;> simp [hx, hy]
      rw [hsum_eq]
      refine Finset.card_bij (fun t _ => (t.1.1, (t.2.1.1, t.2.2.1)))
        (fun t ht => by
          rcases (Finset.mem_filter.mp ht).2 with ⟨hx, hy⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_centralizer_elem.mp t.1.2,
            Prod.ext t.2.1.2 t.2.2.2,
            Prod.ext (congrArg Subtype.val hx) (congrArg Subtype.val hy)⟩)
        (fun t₁ _ t₂ _ h =>
          Prod.ext (Subtype.ext (Prod.mk.inj h).1)
            (Prod.ext (Subtype.ext (Prod.mk.inj (Prod.mk.inj h).2).1)
              (Subtype.ext (Prod.mk.inj (Prod.mk.inj h).2).2)))
        (fun zq hzq => by
          rcases (Finset.mem_filter.mp hzq).2 with ⟨hc, haq, hzq'⟩
          exact ⟨(⟨zq.1, mem_centralizer_elem.mpr hc⟩,
              (⟨zq.2.1, (Prod.mk.inj haq).1⟩, ⟨zq.2.2, (Prod.mk.inj haq).2⟩)),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Subtype.ext (Prod.mk.inj hzq').1, Subtype.ext (Prod.mk.inj hzq').2⟩, rfl⟩)
    have hslice_conj : ∀ (u a : G), sliceComm (u * a * u⁻¹) = sliceComm a := fun u a =>
      Finset.card_bij (fun zq _ => (u⁻¹ * zq.1 * u, u⁻¹ • zq.2))
        (fun zq hzq => by
          rcases (Finset.mem_filter.mp hzq).2 with ⟨hc, haq, hzq'⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
          · have hc' : u⁻¹ * (u * a * u⁻¹ * zq.1) * u = u⁻¹ * (zq.1 * (u * a * u⁻¹)) * u := by
              rw [hc]
            have hL : u⁻¹ * (u * a * u⁻¹ * zq.1) * u = a * (u⁻¹ * zq.1 * u) := by group
            have hR : u⁻¹ * (zq.1 * (u * a * u⁻¹)) * u = u⁻¹ * zq.1 * u * a := by group
            exact hL.symm.trans (hc'.trans hR)
          · have h1 : a • (u⁻¹ • zq.2) = u⁻¹ • ((u * a * u⁻¹) • zq.2) := by
              rw [← mul_smul, ← mul_smul]; congr 1; group
            rw [h1, haq]
          · rw [mul_smul, mul_smul, smul_inv_smul, hzq'])
        (fun zq₁ _ zq₂ _ h => by
          have hz : u * (u⁻¹ * zq₁.1 * u) * u⁻¹ = u * (u⁻¹ * zq₂.1 * u) * u⁻¹ := by
            rw [(Prod.mk.inj h).1]
          refine Prod.ext ?_ (MulAction.injective u⁻¹ (Prod.mk.inj h).2)
          have hgrp : ∀ x y : G, x * (x⁻¹ * y * x) * x⁻¹ = y := fun _ _ => by group
          simpa only [hgrp, mul_one, mul_inv_cancel] using hz)
        (fun zq hzq => by
          rcases (Finset.mem_filter.mp hzq).2 with ⟨hc, haq, hzq'⟩
          refine ⟨(u * zq.1 * u⁻¹, u • zq.2),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩,
            Prod.ext (by group) (inv_smul_smul u zq.2)⟩
          · calc
              u * a * u⁻¹ * (u * zq.1 * u⁻¹) = u * (a * zq.1) * u⁻¹ := by group
              _ = u * (zq.1 * a) * u⁻¹ := by rw [hc]
              _ = u * zq.1 * u⁻¹ * (u * a * u⁻¹) := by group
          · rw [mul_smul, mul_smul, inv_smul_smul, haq]
          · rw [mul_smul, mul_smul, inv_smul_smul, hzq'])
    have hpi_dim : Module.finrank ℂ
        (∀ p : LusztigPair G, Module.End ℂ (simpleKGModuleSpace G X p)) =
        ∑ c : ConjClass G,
          Module.finrank ℂ ↥(centralizerEndSubalgebra (fixedPermRep G X c.rep)) := by
      rw [Module.finrank_pi_fintype]
      refine (Fintype.sum_sigma (f := fun p : LusztigPair G =>
        Module.finrank ℂ (Module.End ℂ (simpleKGModuleSpace G X p)))).trans ?_
      refine Finset.sum_congr rfl fun c _ => ?_
      have hbij := (isotypic_end_equiv_and_trace (fixedPermRep G X c.rep)).1
      let fC : ↥(centralizerEndSubalgebra (fixedPermRep G X c.rep)) →ₗ[ℂ]
          ∀ ρ : IrredRep ↥(Centralizer G c.rep),
            Module.End ℂ (simpleKGModuleSpace G X ⟨c, ρ⟩) :=
        { toFun := fun T ρ => postCompEndAlgHom ρ.rep (fixedPermRep G X c.rep) T
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      exact ((LinearEquiv.ofBijective fC hbij).finrank_eq.trans
        (Module.finrank_pi_fintype ℂ)).symm
    rw [hpi_dim, Finset.mul_sum]
    have hconj_term : ∀ c : ConjClass G,
        Fintype.card G *
          Module.finrank ℂ ↥(centralizerEndSubalgebra (fixedPermRep G X c.rep)) =
        ∑ a ∈ Finset.univ.filter (fun a : G => Quotient.mk (conjSetoid G) a = c),
          sliceComm a := fun c => by
      let Sc := Finset.univ.filter fun a : G => Quotient.mk (conjSetoid G) a = c
      have hconst : ∀ a ∈ Sc, sliceComm a = sliceComm c.rep := fun a ha => by
        have hrel : ∃ u : G, u * c.rep * u⁻¹ = a :=
          Quotient.exact ((Quotient.out_eq c).trans (Finset.mem_filter.mp ha).2.symm)
        rcases hrel with ⟨u, rfl⟩
        exact hslice_conj u c.rep
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
      have hG_eq : Fintype.card G = Sc.card * Fintype.card ↥(Centralizer G c.rep) := by
        have hfib : (Finset.univ : Finset G).card =
            ∑ a ∈ Sc, (Finset.univ.filter fun u : G => u * c.rep * u⁻¹ = a).card :=
          Finset.card_eq_sum_card_fiberwise fun u _ =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Quotient.sound (⟨u, rfl⟩ : (conjSetoid G).r c.rep _)).symm.trans (Quotient.out_eq c)⟩
        have hfcard : ∀ a ∈ Sc,
            (Finset.univ.filter fun u : G => u * c.rep * u⁻¹ = a).card =
              Fintype.card ↥(Centralizer G c.rep) := fun a ha => by
          have hrel : ∃ u : G, u * c.rep * u⁻¹ = a :=
            Quotient.exact ((Quotient.out_eq c).trans (Finset.mem_filter.mp ha).2.symm)
          rcases hrel with ⟨u₀, hu₀⟩
          rw [← Finset.card_univ]
          refine Finset.card_bij
            (fun u hu => ⟨u₀⁻¹ * u, mem_centralizer_elem.mpr <| by
              have h1 : u * c.rep * u⁻¹ = u₀ * c.rep * u₀⁻¹ :=
                (Finset.mem_filter.mp hu).2.trans hu₀.symm
              calc
                c.rep * (u₀⁻¹ * u) = u₀⁻¹ * (u₀ * c.rep * u₀⁻¹) * u := by group
                _ = u₀⁻¹ * (u * c.rep * u⁻¹) * u := by rw [h1]
                _ = u₀⁻¹ * u * c.rep := by group⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun u₁ _ u₂ _ h => mul_left_cancel (congrArg Subtype.val h))
            (fun z _ => ⟨u₀ * z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have hz : z.1 * c.rep = c.rep * z.1 := (mem_centralizer_elem.mp z.2).symm
              calc
                (u₀ * z.1) * c.rep * (u₀ * z.1)⁻¹ = u₀ * (z.1 * c.rep) * z.1⁻¹ * u₀⁻¹ := by group
                _ = u₀ * (c.rep * z.1) * z.1⁻¹ * u₀⁻¹ := by rw [hz]
                _ = u₀ * c.rep * u₀⁻¹ := by group
                _ = a := hu₀⟩, Subtype.ext (inv_mul_cancel_left u₀ z.1)⟩)
        rw [← Finset.card_univ, hfib, Finset.sum_congr rfl hfcard, Finset.sum_const, smul_eq_mul]
      rw [hG_eq, mul_assoc, hslice_dim c.rep]
    simp_rw [hconj_term]
    have hfw : (∑ c : ConjClass G,
        ∑ a ∈ Finset.univ.filter (fun a : G => (Quotient.mk (conjSetoid G) a : ConjClass G) = c),
          sliceComm a) = ∑ a : G, sliceComm a :=
      Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) sliceComm
    refine hfw.trans ?_
    simp only [quadCard, sliceComm, Finset.card_filter]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
  have hdim : Module.finrank ℂ (KGAlgebra G X) =
      Module.finrank ℂ (∀ p : LusztigPair G, Module.End ℂ (simpleKGModuleSpace G X p)) :=
    Nat.eq_of_mul_eq_mul_left Fintype.card_pos (hLHS.trans hRHS.symm)
  have hsurj : Function.Surjective (artinWedderburnHom G X) := by
    change Function.Surjective (artinWedderburnHom G X).toLinearMap
    rw [← LinearMap.range_eq_top]
    have hrk := LinearMap.finrank_range_add_finrank_ker (artinWedderburnHom G X).toLinearMap
    have hk0 : LinearMap.ker (artinWedderburnHom G X).toLinearMap = ⊥ :=
      LinearMap.ker_eq_bot.mpr hinj
    rw [hk0, finrank_bot, add_zero, hdim] at hrk
    exact Submodule.eq_top_of_finrank_eq hrk
  exact ⟨hinj, hsurj⟩

/-- Exact Artin-Wedderburn isomorphism restricted to the active parameter set `M_X(G)`:
`ℂ ⊗_ℤ K_G(X × X) ≅ ∏_{(a, ρ) ∈ M_X(G)} End_ℂ(V_{a, ρ})`. -/
theorem artinWedderburnActiveHom_bijective (G X : Type) [Group G] [Fintype G] [Fintype X]
    [MulAction G X] : Function.Bijective (artinWedderburnActiveHom G X) := by
  let proj : (∀ p : LusztigPair G, Module.End ℂ (simpleKGModuleSpace G X p)) →
      (∀ p : ActiveLusztigPair G X, Module.End ℂ (simpleKGModuleSpace G X p.1)) :=
    fun F p => F p.1
  have hproj : Function.Bijective proj := by
    refine ⟨fun F₁ F₂ h => funext fun p => ?_, fun H => ?_⟩
    · by_cases hp : Nontrivial (simpleKGModuleSpace G X p)
      · exact congrFun h ⟨p, hp⟩
      · have hss : Subsingleton (simpleKGModuleSpace G X p) := not_nontrivial_iff_subsingleton.mp hp
        exact LinearMap.ext fun v => hss.elim _ _
    · classical
      refine ⟨fun p => if hp : Nontrivial (simpleKGModuleSpace G X p) then H ⟨p, hp⟩ else 0,
        funext fun p => dif_pos p.2⟩
  have hcomp : (artinWedderburnActiveHom G X : KGAlgebra G X → _) =
      proj ∘ artinWedderburnHom G X := rfl
  rw [hcomp]; exact Function.Bijective.comp hproj (artinWedderburnHom_bijective G X)

/-- Every active module `V_{a, ρ}` (`(a, ρ) ∈ M_X(G)`) is an irreducible `ℂ ⊗_ℤ K_G(X × X)`-module:
it is nonzero and has no nontrivial invariant `ℂ`-subspaces. -/
theorem simpleKGModule_isIrreducible (G X : Type) [Group G] [Fintype G] [Fintype X]
    [MulAction G X] (p : ActiveLusztigPair G X) :
    Nontrivial (simpleKGModuleSpace G X p.1) ∧
      ∀ U : Submodule ℂ (simpleKGModuleSpace G X p.1),
        (∀ t : KGAlgebra G X, ∀ u ∈ U, simpleKGAlgHom G X p.1 t u ∈ U) →
          U = ⊥ ∨ U = ⊤ := by
  refine ⟨p.2, fun U hU => ?_⟩
  classical
  by_cases h0 : U = ⊥
  · exact Or.inl h0
  · refine Or.inr (Submodule.eq_top_iff'.mpr fun w => ?_)
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    rcases Submodule.exists_isCompl (Submodule.span ℂ ({u} : Set (simpleKGModuleSpace G X p.1)))
      with ⟨C, hC⟩
    let S := Submodule.span ℂ ({u} : Set (simpleKGModuleSpace G X p.1))
    let eSC := Submodule.prodEquivOfIsCompl S C hC
    have hu_mem : u ∈ S := Submodule.subset_span rfl
    let sendS : ↥S →ₗ[ℂ] simpleKGModuleSpace G X p.1 :=
      { toFun := fun s =>
          (Classical.indefiniteDescription (fun c : ℂ => c • u = s.1)
            (Submodule.mem_span_singleton.mp s.2)).1 • w
        map_add' := fun s₁ s₂ => by
          have hc₁ := (Classical.indefiniteDescription (fun c : ℂ => c • u = s₁.1)
            (Submodule.mem_span_singleton.mp s₁.2)).2
          have hc₂ := (Classical.indefiniteDescription (fun c : ℂ => c • u = s₂.1)
            (Submodule.mem_span_singleton.mp s₂.2)).2
          have hc₁₂ := (Classical.indefiniteDescription (fun c : ℂ => c • u = (s₁ + s₂).1)
            (Submodule.mem_span_singleton.mp (s₁ + s₂).2)).2
          have heq : (Classical.indefiniteDescription (fun c : ℂ => c • u = (s₁ + s₂).1)
              (Submodule.mem_span_singleton.mp (s₁ + s₂).2)).1 =
              (Classical.indefiniteDescription (fun c : ℂ => c • u = s₁.1)
                (Submodule.mem_span_singleton.mp s₁.2)).1 +
              (Classical.indefiniteDescription (fun c : ℂ => c • u = s₂.1)
                (Submodule.mem_span_singleton.mp s₂.2)).1 :=
            smul_left_injective ℂ hu0 (by dsimp only; rw [hc₁₂, add_smul, hc₁, hc₂]; rfl)
          rw [heq, add_smul]
        map_smul' := fun a s => by
          have hc := (Classical.indefiniteDescription (fun c : ℂ => c • u = s.1)
            (Submodule.mem_span_singleton.mp s.2)).2
          have hca := (Classical.indefiniteDescription (fun c : ℂ => c • u = (a • s).1)
            (Submodule.mem_span_singleton.mp (a • s).2)).2
          have heq : (Classical.indefiniteDescription (fun c : ℂ => c • u = (a • s).1)
              (Submodule.mem_span_singleton.mp (a • s).2)).1 =
              a * (Classical.indefiniteDescription (fun c : ℂ => c • u = s.1)
                (Submodule.mem_span_singleton.mp s.2)).1 :=
            smul_left_injective ℂ hu0 (by dsimp only; rw [hca, mul_smul, hc]; rfl)
          dsimp only [RingHom.id_apply]
          rw [heq, mul_smul] }
    let T : Module.End ℂ (simpleKGModuleSpace G X p.1) :=
      sendS.comp ((LinearMap.fst ℂ ↥S ↥C).comp eSC.symm.toLinearMap)
    have hTu : T u = w := by
      have hfst : (eSC.symm u).1 = ⟨u, hu_mem⟩ := by
        have h1 := eSC.symm_apply_apply (⟨u, hu_mem⟩, (0 : ↥C))
        have he : eSC (⟨u, hu_mem⟩, 0) = u := add_zero u
        rw [he] at h1
        exact congrArg Prod.fst h1
      change sendS (eSC.symm u).1 = w
      rw [hfst]
      have hc := (Classical.indefiniteDescription (fun c : ℂ => c • u = u)
        (Submodule.mem_span_singleton.mp hu_mem)).2
      have hc1 : (Classical.indefiniteDescription (fun c : ℂ => c • u = u)
          (Submodule.mem_span_singleton.mp hu_mem)).1 = 1 :=
        smul_left_injective ℂ hu0 (hc.trans (one_smul ℂ u).symm)
      dsimp only [sendS, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hc1, one_smul]
    let F : ∀ q : ActiveLusztigPair G X, Module.End ℂ (simpleKGModuleSpace G X q.1) :=
      fun q => if h : q = p then h ▸ T else 0
    obtain ⟨t, ht⟩ := (artinWedderburnActiveHom_bijective G X).2 F
    have htp : simpleKGAlgHom G X p.1 t = T := by
      have := congrFun ht p
      simpa [artinWedderburnActiveHom, F] using this
    rw [← hTu, ← htp]
    exact hU t u hu

/-- Explicit Fourier trace formula for the action of a bundle class `1 ⊗ [V]` on Lusztig's simple
module `V_{a, ρ}` (`p = (c, ρ) ∈ M(G)`, `a = c.rep`):
`tr(1 ⊗ [V] | V_{a, ρ}) = |Z_G(a)|⁻¹ ∑_{z ∈ Z_G(a)} χ_ρ(z⁻¹) ∑_{x ∈ X^a} tr(a | V_{x, z • x})`. -/
theorem trace_simpleKGModule_classOf {G X : Type} [Group G] [Fintype G] [Fintype X]
    [MulAction G X] [DecidableEq X] (p : LusztigPair G) (V : EquivBundle G (X × X)) :
    LinearMap.trace ℂ (simpleKGModuleSpace G X p)
      (simpleKGAlgHom G X p (KGAlgebra.classOf V)) =
      (Fintype.card ↥(Centralizer G p.1.rep) : ℂ)⁻¹ *
        ∑ z : ↥(Centralizer G p.1.rep), p.2.character z⁻¹ *
          ∑ x : FixedPt X p.1.rep, V.fiberTrace p.1.rep (x.1, z.1 • x.1) := by
  classical
  have htr := (isotypic_end_equiv_and_trace (fixedPermRep G X p.1.rep)).2
    (sliceAlgHom G X p.1.rep (KGAlgebra.classOf V)) p.2
  refine htr.trans ?_
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 1
  let L : (FixedPt X p.1.rep → ℂ) →ₗ[ℂ] (FixedPt X p.1.rep → ℂ) :=
    (sliceAlgHom G X p.1.rep (KGAlgebra.classOf V)).1.comp ((fixedPermRep G X p.1.rep).rho z)
  change LinearMap.trace ℂ (FixedPt X p.1.rep → ℂ) L = _
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (FixedPt X p.1.rep))]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Pi.basisFun_apply,
    Pi.basisFun_repr]
  refine Finset.sum_congr rfl fun x _ => ?_
  change (sliceAlgHom G X p.1.rep (KGAlgebra.classOf V)).1
    ((fixedPermRep G X p.1.rep).rho z (Pi.single x 1)) x = _
  refine (sliceAlgHom_classOf p.1.rep V _ x).trans ?_
  rw [Finset.sum_eq_single (z • x)]
  · have h1 : ((fixedPermRep G X p.1.rep).rho z (Pi.single x 1)) (z • x) = 1 := by
      change (Pi.single x (1 : ℂ) : FixedPt X p.1.rep → ℂ) (z⁻¹ • (z • x)) = 1
      rw [inv_smul_smul, Pi.single_eq_same]
    rw [h1, mul_one]
    rfl
  · intro y _ hy
    have h0 : ((fixedPermRep G X p.1.rep).rho z (Pi.single x 1)) y = 0 := by
      change (Pi.single x (1 : ℂ) : FixedPt X p.1.rep → ℂ) (z⁻¹ • y) = 0
      have hne : z⁻¹ • y ≠ x := fun he => hy (by rw [← he, smul_inv_smul])
      exact Pi.single_eq_of_ne (M := fun _ : FixedPt X p.1.rep => ℂ) hne (1 : ℂ)
    rw [h0, mul_zero]
  · intro hx; exact False.elim (hx (Finset.mem_univ (z • x)))

/-- Finite-dimensional modules over a finite product of full matrix algebras `∏_i End_ℂ(W_i)`
(with each `W_i` finite-dimensional and nontrivial) decompose canonically as `⊕_i W_i^{⊕ n_i}`,
with multiplicities `n_i` uniquely determined by the module trace. -/
private lemma prodEnd_module_decomp {ι : Type*} [Finite ι]
    (W : ι → Type) [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)] [∀ i, Module.Finite ℂ (W i)]
    (hW : ∀ i : ι, Nontrivial (W i))
    (M : Type*) [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M]
    [Module (∀ i : ι, Module.End ℂ (W i)) M]
    [IsScalarTower ℂ (∀ i : ι, Module.End ℂ (W i)) M] :
    ∃ (n : ι → ℕ) (e : M ≃ₗ[ℂ] ∀ i : ι, Fin (n i) → W i),
      (∀ (a : ∀ i : ι, Module.End ℂ (W i)) (m : M) (i : ι) (r : Fin (n i)),
        e (a • m) i r = a i (e m i r)) ∧
      (∀ i : ι,
        ∃ e₀ : ∀ j : ι, Module.End ℂ (W j),
          (∀ j : ι, (j = i → LinearMap.trace ℂ (W j) (e₀ j) = 1) ∧
            (j ≠ i → LinearMap.trace ℂ (W j) (e₀ j) = 0)) ∧
          LinearMap.trace ℂ M (DistribSMul.toLinearMap ℂ M e₀) = (n i : ℂ)) := by
  classical
  cases nonempty_fintype ι
  let A := ∀ i : ι, Module.End ℂ (W i)
  let κ : ι → Type _ := fun i => Module.Free.ChooseBasisIndex ℂ (W i)
  let b : ∀ i : ι, Module.Basis (κ i) ℂ (W i) := fun i => Module.Free.chooseBasis ℂ (W i)
  have hne : ∀ i : ι, Nonempty (κ i) := fun i => by
    have hpos : 0 < Module.finrank ℂ (W i) := Module.finrank_pos_iff.mpr (hW i)
    rw [Module.finrank_eq_card_basis (b i)] at hpos
    exact Fintype.card_pos_iff.mp hpos
  let k₀ : ∀ i : ι, κ i := fun i => (Classical.indefiniteDescription (fun _ : κ i => True)
    ⟨@Classical.arbitrary (κ i) (hne i), trivial⟩).1
  let matUnit : ∀ (i : ι), κ i → κ i → Module.End ℂ (W i) := fun i p q =>
    (b i).constr ℂ fun r => if r = q then b i p else 0
  have hmu_apply : ∀ (i : ι) (p q r : κ i),
      matUnit i p q (b i r) = if r = q then b i p else 0 := fun i p q r =>
    (b i).constr_basis ℂ _ r
  let E : ∀ (i : ι), κ i → κ i → A := fun i p q j =>
    if h : i = j then depLinearCast (fun k => Module.End ℂ (W k)) h (matUnit i p q) else 0
  have hE_same : ∀ (i : ι) (p q : κ i), E i p q i = matUnit i p q := fun _ _ _ => dif_pos rfl
  have hE_ne : ∀ {i j : ι} (_ : i ≠ j) (p q : κ i), E i p q j = 0 := fun h _ _ => dif_neg h
  have hE_mul : ∀ (i₁ : ι) (p₁ q₁ : κ i₁) (i₂ : ι) (p₂ q₂ : κ i₂),
      E i₁ p₁ q₁ * E i₂ p₂ q₂ =
        if h : i₁ = i₂ then (if h ▸ q₁ = p₂ then E i₁ p₁ (h.symm ▸ q₂) else 0) else 0 := by
    intro i₁ p₁ q₁ i₂ p₂ q₂
    by_cases h : i₁ = i₂
    · subst h
      rw [dif_pos rfl]
      by_cases hq : q₁ = p₂
      · subst hq
        rw [if_pos rfl]
        funext j
        by_cases hj : i₁ = j
        · subst hj; change E i₁ p₁ q₁ i₁ * E i₁ q₁ q₂ i₁ = E i₁ p₁ q₂ i₁
          rw [hE_same, hE_same, hE_same]
          exact (b i₁).ext fun r => by
            change matUnit i₁ p₁ q₁ (matUnit i₁ q₁ q₂ (b i₁ r)) = matUnit i₁ p₁ q₂ (b i₁ r)
            rw [hmu_apply i₁ q₁ q₂ r, hmu_apply i₁ p₁ q₂ r]
            by_cases hr : r = q₂
            · rw [if_pos hr, if_pos hr, hmu_apply, if_pos rfl]
            · rw [if_neg hr, if_neg hr, map_zero]
        · change E i₁ p₁ q₁ j * E i₁ q₁ q₂ j = E i₁ p₁ q₂ j
          rw [hE_ne hj, hE_ne hj, hE_ne hj, zero_mul]
      · rw [if_neg hq]; funext j; change E i₁ p₁ q₁ j * E i₁ p₂ q₂ j = 0
        by_cases hj : i₁ = j
        · subst hj; rw [hE_same, hE_same]
          exact (b i₁).ext fun r => by
            simp only [Module.End.mul_apply, LinearMap.zero_apply, hmu_apply]
            by_cases hr : r = q₂
            · rw [if_pos hr, hmu_apply, if_neg (Ne.symm hq)]
            · rw [if_neg hr, map_zero]
        · rw [hE_ne hj, zero_mul]
    · rw [dif_neg h]; funext j; change E i₁ p₁ q₁ j * E i₂ p₂ q₂ j = 0
      by_cases hj₁ : i₁ = j
      · subst hj₁; rw [hE_ne (Ne.symm h), mul_zero]
      · rw [hE_ne hj₁, zero_mul]
  have hE_decomp : ∀ a : A,
      a = ∑ i : ι, ∑ p : κ i, ∑ q : κ i, ((b i).repr (a i (b i q)) p) • E i p q := by
    intro a
    funext j
    have hs : (∑ i : ι, ∑ p : κ i, ∑ q : κ i,
        ((b i).repr (a i (b i q)) p) • E i p q) j =
        ∑ i : ι, ∑ p : κ i, ∑ q : κ i, ((b i).repr (a i (b i q)) p) • E i p q j := by
      rw [Finset.sum_apply]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_apply]; exact Finset.sum_congr rfl fun p _ => Finset.sum_apply _ _ _
    rw [hs, Finset.sum_eq_single j]
    · simp_rw [hE_same]
      refine (b j).ext fun r => ?_
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, hmu_apply, smul_ite, smul_zero]
      conv_rhs =>
        arg 2; ext p
        rw [Finset.sum_eq_single r (fun q _ hqr => if_neg (Ne.symm hqr))
          (fun hr => False.elim (hr (Finset.mem_univ r))), if_pos rfl]
      exact ((b j).sum_repr (a j (b j r))).symm
    · intro i _ hij
      refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
      rw [hE_ne hij, smul_zero]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  have hE_one : (∑ i : ι, ∑ p : κ i, E i p p) = (1 : A) := by
    funext j
    have hs : (∑ i : ι, ∑ p : κ i, E i p p) j = ∑ i : ι, ∑ p : κ i, E i p p j := by
      rw [Finset.sum_apply]; exact Finset.sum_congr rfl fun i _ => Finset.sum_apply _ _ _
    rw [hs, Finset.sum_eq_single j]
    · simp_rw [hE_same]
      refine (b j).ext fun r => ?_
      simp only [LinearMap.sum_apply, hmu_apply]
      rw [Finset.sum_eq_single r]
      · exact if_pos rfl
      · intro p _ hpr; exact if_neg (Ne.symm hpr)
      · intro hr; exact False.elim (hr (Finset.mem_univ r))
    · intro i _ hij; exact Finset.sum_eq_zero fun p _ => hE_ne hij p p
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  let P : ∀ i : ι, M →ₗ[ℂ] M := fun i => DistribSMul.toLinearMap ℂ M (E i (k₀ i) (k₀ i))
  have hP_idem : ∀ i : ι, (P i).comp (P i) = P i := fun i => by
    ext m
    change E i (k₀ i) (k₀ i) • (E i (k₀ i) (k₀ i) • m) = E i (k₀ i) (k₀ i) • m
    rw [← mul_smul, hE_mul, dif_pos rfl, if_pos rfl]
  let U : ∀ i : ι, Submodule ℂ M := fun i => LinearMap.range (P i)
  let n : ι → ℕ := fun i => Module.finrank ℂ ↥(U i)
  let c : ∀ i : ι, Module.Basis (Fin (n i)) ℂ ↥(U i) := fun i => Module.finBasis ℂ ↥(U i)
  have hmemU : ∀ (i : ι) (p : κ i) (m : M), E i (k₀ i) p • m ∈ U i := fun i p m =>
    ⟨E i (k₀ i) p • m, by
      change E i (k₀ i) (k₀ i) • (E i (k₀ i) p • m) = E i (k₀ i) p • m
      rw [← mul_smul, hE_mul, dif_pos rfl, if_pos rfl]⟩
  let Ψ : M →ₗ[ℂ] ∀ i : ι, Fin (n i) → W i :=
    { toFun := fun m i r =>
        ∑ p : κ i, ((c i).repr ⟨E i (k₀ i) p • m, hmemU i p m⟩ r) • b i p
      map_add' := fun m₁ m₂ => funext fun i => funext fun r => by
        dsimp only [Pi.add_apply]
        rw [← Finset.sum_add_distrib]
        simp_rw [← add_smul]
        refine Finset.sum_congr rfl fun p _ => ?_
        congr 2
        have hsub : (⟨E i (k₀ i) p • (m₁ + m₂), hmemU i p (m₁ + m₂)⟩ : ↥(U i)) =
            ⟨E i (k₀ i) p • m₁, hmemU i p m₁⟩ + ⟨E i (k₀ i) p • m₂, hmemU i p m₂⟩ :=
          Subtype.ext (smul_add _ m₁ m₂)
        rw [hsub, map_add, Finsupp.add_apply]
      map_smul' := fun α m => funext fun i => funext fun r => by
        dsimp only [Pi.smul_apply, RingHom.id_apply]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        have hsub : (⟨E i (k₀ i) p • (α • m), hmemU i p (α • m)⟩ : ↥(U i)) =
            α • ⟨E i (k₀ i) p • m, hmemU i p m⟩ :=
          Subtype.ext (smul_comm (E i (k₀ i) p) α m)
        rw [hsub, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_smul] }
  let Φ : (∀ i : ι, Fin (n i) → W i) →ₗ[ℂ] M :=
    { toFun := fun f =>
        ∑ i : ι, ∑ r : Fin (n i), ∑ p : κ i,
          ((b i).repr (f i r) p) • (E i p (k₀ i) • (c i r).1)
      map_add' := fun f₁ f₂ => by
        simp only [Pi.add_apply, map_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun α f => by
        simp only [Pi.smul_apply, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_smul,
          RingHom.id_apply, Finset.smul_sum] }
  have hleft : ∀ m : M, Φ (Ψ m) = m := fun m => by
    simp only [Φ, Ψ, LinearMap.coe_mk, AddHom.coe_mk]
    have hstep : ∀ i : ι,
        (∑ r : Fin (n i), ∑ p : κ i,
          ((b i).repr (∑ q : κ i, ((c i).repr ⟨E i (k₀ i) q • m, hmemU i q m⟩ r) • b i q) p) •
            (E i p (k₀ i) • (c i r).1)) =
        ∑ p : κ i, E i p p • m := fun i => by
      have hcoord : ∀ (r : Fin (n i)) (p : κ i),
          (b i).repr (∑ q : κ i, ((c i).repr ⟨E i (k₀ i) q • m, hmemU i q m⟩ r) • b i q) p =
            (c i).repr ⟨E i (k₀ i) p • m, hmemU i p m⟩ r := fun r p => by
        rw [map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single p]
        · simp
        · intro q _ hqp
          rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul,
            Finsupp.single_eq_of_ne (Ne.symm hqp), mul_zero]
        · intro hp; exact False.elim (hp (Finset.mem_univ p))
      simp_rw [hcoord]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hlin : ∀ r : Fin (n i),
          ((c i).repr ⟨E i (k₀ i) p • m, hmemU i p m⟩ r) • (E i p (k₀ i) • (c i r).1) =
            E i p (k₀ i) • (((c i).repr ⟨E i (k₀ i) p • m, hmemU i p m⟩ r) • (c i r).1) :=
        fun r => (smul_comm (E i p (k₀ i)) _ _).symm
      simp_rw [hlin, ← Finset.smul_sum]
      have hsumc : (∑ r : Fin (n i),
          ((c i).repr ⟨E i (k₀ i) p • m, hmemU i p m⟩ r) • (c i r).1) =
          E i (k₀ i) p • m := by
        have hs := congrArg Subtype.val ((c i).sum_repr ⟨E i (k₀ i) p • m, hmemU i p m⟩)
        rwa [Submodule.coe_sum] at hs
      rw [hsumc, ← mul_smul, hE_mul, dif_pos rfl, if_pos rfl]
    simp_rw [hstep, ← Finset.sum_smul, hE_one, one_smul]
  have hright : ∀ f : (∀ i : ι, Fin (n i) → W i), Ψ (Φ f) = f := fun f => by
    funext i₀ r₀
    have hE_act : ∀ (p₀ : κ i₀),
        E i₀ (k₀ i₀) p₀ • Φ f =
          ∑ r : Fin (n i₀), ((b i₀).repr (f i₀ r) p₀) • (c i₀ r).1 := fun p₀ => by
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Finset.smul_sum]
      rw [Finset.sum_eq_single i₀]
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_eq_single p₀]
        · rw [smul_comm, ← mul_smul, hE_mul, dif_pos rfl, if_pos rfl]
          rcases (c i₀ r).2 with ⟨y, hy⟩
          have hu : E i₀ (k₀ i₀) (k₀ i₀) • (c i₀ r).1 = (c i₀ r).1 := by
            rw [← hy]
            exact LinearMap.congr_fun (hP_idem i₀) y
          rw [hu]
        · intro p _ hp
          rw [smul_comm, ← mul_smul, hE_mul, dif_pos rfl, if_neg (Ne.symm hp), zero_smul, smul_zero]
        · intro hp; exact False.elim (hp (Finset.mem_univ p₀))
      · intro i _ hi
        refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun p _ => ?_
        rw [smul_comm, ← mul_smul, hE_mul, dif_neg (Ne.symm hi), zero_smul, smul_zero]
      · intro hi; exact False.elim (hi (Finset.mem_univ i₀))
    change ∑ p₀ : κ i₀, ((c i₀).repr ⟨E i₀ (k₀ i₀) p₀ • Φ f, hmemU i₀ p₀ (Φ f)⟩ r₀) • b i₀ p₀ =
      f i₀ r₀
    have hsub : ∀ p₀ : κ i₀,
        (c i₀).repr ⟨E i₀ (k₀ i₀) p₀ • Φ f, hmemU i₀ p₀ (Φ f)⟩ r₀ =
          (b i₀).repr (f i₀ r₀) p₀ := fun p₀ => by
      have heq : (⟨E i₀ (k₀ i₀) p₀ • Φ f, hmemU i₀ p₀ (Φ f)⟩ : ↥(U i₀)) =
          ∑ r : Fin (n i₀), ((b i₀).repr (f i₀ r) p₀) • c i₀ r :=
        Subtype.ext ((hE_act p₀).trans
          (map_sum (U i₀).subtype (fun r : Fin (n i₀) =>
            ((b i₀).repr (f i₀ r) p₀) • c i₀ r) Finset.univ).symm)
      rw [heq, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single r₀]
      · simp
      · intro r _ hr; simp [Finsupp.single_eq_of_ne (Ne.symm hr)]
      · intro hr; exact False.elim (hr (Finset.mem_univ r₀))
    simp_rw [hsub]
    exact (b i₀).sum_repr (f i₀ r₀)
  have hact : ∀ (a : A) (m : M) (i : ι) (r : Fin (n i)),
      Ψ (a • m) i r = a i (Ψ m i r) := fun a m i r => by
    have hmul_row : ∀ p : κ i,
        E i (k₀ i) p * a = ∑ q : κ i, ((b i).repr (a i (b i q)) p) • E i (k₀ i) q := by
      intro p
      have hda : E i (k₀ i) p * a = E i (k₀ i) p * ∑ j : ι, ∑ p' : κ j, ∑ q : κ j,
          ((b j).repr (a j (b j q)) p') • E j p' q :=
        congrArg (E i (k₀ i) p * ·) (hE_decomp a)
      have hmsc : ∀ (j : ι) (p' q : κ j) (c : ℂ),
          E i (k₀ i) p * (c • E j p' q) = c • (E i (k₀ i) p * E j p' q) :=
        fun j p' q c => funext fun t => LinearMap.ext fun w =>
          map_smul (E i (k₀ i) p t) c (E j p' q t w)
      rw [hda, Finset.mul_sum]
      simp_rw [Finset.mul_sum, hmsc]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single p]
        · refine Finset.sum_congr rfl fun q _ => ?_
          rw [hE_mul, dif_pos rfl, if_pos rfl]
        · intro p' _ hp'
          refine Finset.sum_eq_zero fun q _ => ?_
          rw [hE_mul, dif_pos rfl, if_neg (Ne.symm hp'), smul_zero]
        · intro hp; exact False.elim (hp (Finset.mem_univ p))
      · intro j _ hj
        refine Finset.sum_eq_zero fun p' _ => Finset.sum_eq_zero fun q _ => ?_
        rw [hE_mul, dif_neg (Ne.symm hj), smul_zero]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    change ∑ p : κ i, ((c i).repr ⟨E i (k₀ i) p • (a • m), _⟩ r) • b i p =
      a i (∑ q : κ i, ((c i).repr ⟨E i (k₀ i) q • m, _⟩ r) • b i q)
    have hsub : ∀ p : κ i,
        (c i).repr ⟨E i (k₀ i) p • (a • m), hmemU i p (a • m)⟩ r =
          ∑ q : κ i, ((b i).repr (a i (b i q)) p) *
            ((c i).repr ⟨E i (k₀ i) q • m, hmemU i q m⟩ r) := fun p => by
      have heq : (⟨E i (k₀ i) p • (a • m), hmemU i p (a • m)⟩ : ↥(U i)) =
          ∑ q : κ i, ((b i).repr (a i (b i q)) p) • ⟨E i (k₀ i) q • m, hmemU i q m⟩ := by
        apply Subtype.ext
        change E i (k₀ i) p • (a • m) = (U i).subtype (∑ q : κ i, _)
        rw [map_sum]; dsimp only [Submodule.coe_subtype, SetLike.val_smul]
        rw [← mul_smul, hmul_row p, Finset.sum_smul]
        exact Finset.sum_congr rfl fun q _ => smul_assoc _ _ _
      rw [heq, map_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun q _ => by
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    simp_rw [hsub, Finset.sum_smul, map_sum, map_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp_rw [mul_comm _ ((c i).repr _ r), mul_smul, ← Finset.smul_sum, (b i).sum_repr]
  refine ⟨n,
    { toFun := Ψ, invFun := Φ, left_inv := hleft, right_inv := hright,
      map_add' := Ψ.map_add, map_smul' := Ψ.map_smul },
    hact, fun i => ⟨E i (k₀ i) (k₀ i), fun j => ?_,
      trace_eq_finrank_range_of_idem (P i) (hP_idem i)⟩⟩
  refine ⟨fun hij => ?_, fun hij => ?_⟩
  · subst hij; rw [hE_same, LinearMap.trace_eq_matrix_trace ℂ (b j)]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, hmu_apply]
    rw [Finset.sum_eq_single (k₀ j)]
    · simp [Finsupp.single_eq_same]
    · intro r _ hr; simp [hr]
    · intro hk; exact False.elim (hk (Finset.mem_univ (k₀ j)))
  · rw [hE_ne (Ne.symm hij), map_zero]

private lemma trace_prodEnd_idem {ι : Type*} [Finite ι]
    {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)] [∀ i, Module.Finite ℂ (W i)]
    {M : Type*} [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M]
    {n : ι → ℕ} {T : M →ₗ[ℂ] M} {e₀ : ∀ i, W i →ₗ[ℂ] W i}
    (e : M ≃ₗ[ℂ] (∀ i : ι, Fin (n i) → W i))
    (hact : ∀ (m : M) (q : ι) (r : Fin (n q)), e (T m) q r = e₀ q (e m q r))
    (p : ι) (hp1 : p = p → LinearMap.trace ℂ (W p) (e₀ p) = 1)
    (hp0 : ∀ q : ι, q ≠ p → LinearMap.trace ℂ (W q) (e₀ q) = 0) :
    LinearMap.trace ℂ M T = (n p : ℂ) := by
  classical
  have := Fintype.ofFinite ι
  let La : (∀ q : ι, Fin (n q) → W q) →ₗ[ℂ] (∀ q : ι, Fin (n q) → W q) :=
    { toFun := fun f q r => e₀ q (f q r)
      map_add' := fun f₁ f₂ => funext fun q => funext fun r => map_add (e₀ q) _ _
      map_smul' := fun c f => funext fun q => funext fun r => map_smul (e₀ q) c _ }
  have hconj : T = e.symm.toLinearMap.comp (La.comp e.toLinearMap) := LinearMap.ext fun m =>
    e.injective (by rw [LinearMap.comp_apply, LinearEquiv.coe_coe, e.apply_symm_apply]
                    exact funext fun q => funext fun r => hact m q r)
  have hid : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id :=
    LinearMap.ext e.apply_symm_apply
  rw [hconj, trace_comp_comm, LinearMap.comp_assoc, hid, LinearMap.comp_id]
  have hLa := trace_shiftedPi (fun q : ι => Fin (n q) → W q) id fun q =>
    { toFun := fun g r => e₀ q (g r)
      map_add' := fun g₁ g₂ => funext fun r => map_add (e₀ q) _ _
      map_smul' := fun c g => funext fun r => map_smul (e₀ q) c _ }
  have hsum : LinearMap.trace ℂ (∀ q : ι, Fin (n q) → W q) La =
      ∑ q : ι, (n q : ℂ) * LinearMap.trace ℂ (W q) (e₀ q) :=
    hLa.trans (Finset.sum_congr rfl fun q _ => by
      have hq : id q = q := rfl; rw [dif_pos hq]
      refine (trace_shiftedPi (fun _ : Fin (n q) => W q) id (fun _ => e₀ q)).trans ?_
      refine (Finset.sum_congr rfl fun r _ => by
        have hr : id r = r := rfl; rw [dif_pos hr]
        exact congrArg (LinearMap.trace ℂ (W q)) (LinearMap.comp_id (e₀ q))).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  rw [hsum, Finset.sum_eq_single p (fun q _ hq => by rw [hp0 q hq, mul_zero])
    (fun h => False.elim (h (Finset.mem_univ p))), hp1 rfl, mul_one]

/-- Any two finite-dimensional `ℂ ⊗_ℤ K_G(X × X)`-modules with identical traces on all bundle
classes `1 ⊗ [V]` are `ℂ ⊗_ℤ K_G(X × X)`-linearly isomorphic. -/
private lemma kgModule_equiv_of_trace_eq {G X : Type} [Group G] [Fintype G] [Fintype X]
    [MulAction G X]
    (M₁ : Type*) [AddCommGroup M₁] [Module ℂ M₁] [Module.Finite ℂ M₁]
    [Module (KGAlgebra G X) M₁] [IsScalarTower ℂ (KGAlgebra G X) M₁]
    (M₂ : Type*) [AddCommGroup M₂] [Module ℂ M₂] [Module.Finite ℂ M₂]
    [Module (KGAlgebra G X) M₂] [IsScalarTower ℂ (KGAlgebra G X) M₂]
    (htr : ∀ V : EquivBundle G (X × X),
      LinearMap.trace ℂ M₁ (DistribSMul.toLinearMap ℂ M₁ (KGAlgebra.classOf V)) =
        LinearMap.trace ℂ M₂ (DistribSMul.toLinearMap ℂ M₂ (KGAlgebra.classOf V))) :
    ∃ e : M₁ ≃ₗ[ℂ] M₂, ∀ (t : KGAlgebra G X) (m : M₁), e (t • m) = t • e m := by
  classical
  have htr_all : ∀ t : KGAlgebra G X,
      LinearMap.trace ℂ M₁ (DistribSMul.toLinearMap ℂ M₁ t) =
        LinearMap.trace ℂ M₂ (DistribSMul.toLinearMap ℂ M₂ t) := fun t => by
    let bA := kgTensorBasis G (X × X)
    have ht : t = ∑ b : IrredBundleClass G (X × X),
        (bA.repr t b) • KGAlgebra.classOf b.rep := by
      refine (bA.sum_repr t).symm.trans (Finset.sum_congr rfl fun b _ => ?_)
      rw [kgTensorBasis_apply]; rfl
    have hlin₁ : DistribSMul.toLinearMap ℂ M₁ t =
        ∑ b : IrredBundleClass G (X × X),
          (bA.repr t b) • DistribSMul.toLinearMap ℂ M₁ (KGAlgebra.classOf b.rep) := by
      ext m; conv_lhs => rw [ht]
      simp [Finset.sum_smul]
    have hlin₂ : DistribSMul.toLinearMap ℂ M₂ t =
        ∑ b : IrredBundleClass G (X × X),
          (bA.repr t b) • DistribSMul.toLinearMap ℂ M₂ (KGAlgebra.classOf b.rep) := by
      ext m; conv_lhs => rw [ht]
      simp [Finset.sum_smul]
    rw [hlin₁, hlin₂, map_sum, map_sum]
    refine Finset.sum_congr rfl fun b _ => by rw [map_smul, map_smul, htr b.rep]
  let ι := ActiveLusztigPair G X
  let W : ι → Type := fun p => simpleKGModuleSpace G X p.1
  let A := ∀ p : ι, Module.End ℂ (W p)
  let awEquiv : KGAlgebra G X ≃ₐ[ℂ] A :=
    AlgEquiv.ofBijective (artinWedderburnActiveHom G X) (artinWedderburnActiveHom_bijective G X)
  let mod₁ : Module A M₁ := Module.compHom M₁ awEquiv.symm.toRingHom
  let tow₁ : @IsScalarTower ℂ A M₁ _ mod₁.toSMul _ :=
    @IsScalarTower.mk ℂ A M₁ _ mod₁.toSMul _ fun c a m => by
      change awEquiv.symm (c • a) • m = c • (awEquiv.symm a • m)
      rw [map_smul, smul_assoc]
  let mod₂ : Module A M₂ := Module.compHom M₂ awEquiv.symm.toRingHom
  let tow₂ : @IsScalarTower ℂ A M₂ _ mod₂.toSMul _ :=
    @IsScalarTower.mk ℂ A M₂ _ mod₂.toSMul _ fun c a m => by
      change awEquiv.symm (c • a) • m = c • (awEquiv.symm a • m)
      rw [map_smul, smul_assoc]
  rcases @prodEnd_module_decomp ι _ W _ _ _ (fun p => p.2) M₁ _ _ _ mod₁ tow₁ with
    ⟨n₁, e₁, hact₁, hchar₁⟩
  rcases @prodEnd_module_decomp ι _ W _ _ _ (fun p => p.2) M₂ _ _ _ mod₂ tow₂ with
    ⟨n₂, e₂, hact₂, hchar₂⟩
  have hn : n₁ = n₂ := funext fun p => by
    rcases hchar₁ p with ⟨e₀, he₀, h1⟩
    rcases hchar₂ p with ⟨_, _, _⟩
    have h2' : LinearMap.trace ℂ M₂ (DistribSMul.toLinearMap ℂ M₂ (awEquiv.symm e₀)) =
        (n₂ p : ℂ) :=
      trace_prodEnd_idem e₂ (fun m q r => hact₂ e₀ m q r) p (he₀ p).1 (fun q hq => (he₀ q).2 hq)
    exact Nat.cast_inj.mp (h1.symm.trans ((htr_all (awEquiv.symm e₀)).trans h2'))
  let castN : (∀ p : ι, Fin (n₁ p) → W p) ≃ₗ[ℂ] (∀ p : ι, Fin (n₂ p) → W p) :=
    LinearEquiv.piCongrRight fun p =>
      depLinearCast (fun k : ℕ => Fin k → W p) (congrFun hn p)
  have hcast_act : ∀ (a : A) (f : ∀ p : ι, Fin (n₁ p) → W p) (p : ι) (r : Fin (n₂ p)),
      castN (fun q s => a q (f q s)) p r = a p (castN f p r) := by
    subst hn
    intro _ _ _ _; rfl
  refine ⟨(e₁.trans castN).trans e₂.symm, fun t m => ?_⟩
  apply e₂.injective
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  have ht_eq : t = awEquiv.symm (awEquiv t) := (awEquiv.symm_apply_apply t).symm
  funext p r
  have hL1 : e₁ (t • m) = fun q s => (awEquiv t) q (e₁ m q s) :=
    funext fun q => funext fun s => by
    conv_lhs => rw [ht_eq]
    exact hact₁ (awEquiv t) m q s
  have hR2 : e₂ (t • e₂.symm (castN (e₁ m))) p r =
      (awEquiv t) p (e₂ (e₂.symm (castN (e₁ m))) p r) := by
    conv_lhs => rw [ht_eq]
    exact hact₂ (awEquiv t) (e₂.symm (castN (e₁ m))) p r
  rw [hL1, hcast_act, hR2, e₂.apply_symm_apply]

/-! ### Section 4. Universal Integral Positivity for All Normal Subgroup Pairs `H ⊴ H' ≤ G` -/

/-- Canonical `Z_G(a)`-equivariant projection `(G/H)^a → (G/H')^a` for `H ≤ H' ≤ G`. -/
def cosetFixedMap {G : Type} [Group G] {H H' : Subgroup G} (hle : H ≤ H') (a : G)
    (q : FixedPt (G ⧸ H) a) : FixedPt (G ⧸ H') a :=
  ⟨Quotient.liftOn q.1 (fun u : G => (u : G ⧸ H'))
      (fun _ _ h => QuotientGroup.eq.mpr (hle (QuotientGroup.leftRel_apply.mp h))),
    Quotient.inductionOn q.1
      (fun u (hu : ((a * u : G) : G ⧸ H) = (u : G ⧸ H)) =>
        QuotientGroup.eq.mpr (hle (QuotientGroup.eq.mp hu))) q.2⟩

/-- Image `im((G/H)^a → (G/H')^a)` as a finite `Z_G(a)`-set. -/
def CosetFixedImage (G : Type) [Group G] (H H' : Subgroup G) (hpair : IsNormalPair H H')
    (a : G) : Type :=
  {q' : FixedPt (G ⧸ H') a // ∃ q : FixedPt (G ⧸ H) a, cosetFixedMap hpair.1 a q = q'}

noncomputable instance cosetFixedImageFintype (G : Type) [Group G] [Fintype G]
    (H H' : Subgroup G) (hpair : IsNormalPair H H') (a : G) :
    Fintype (CosetFixedImage G H H' hpair a) :=
  let finQ : Finite (G ⧸ H') :=
    Finite.of_surjective (fun g : G => (g : G ⧸ H')) QuotientGroup.mk_surjective
  let finF : Finite (FixedPt (G ⧸ H') a) := @Subtype.finite (G ⧸ H') finQ _
  @Fintype.ofFinite (CosetFixedImage G H H' hpair a) (@Subtype.finite _ finF _)

instance cosetFixedImageAction (G : Type) [Group G] (H H' : Subgroup G)
    (hpair : IsNormalPair H H') (a : G) :
    MulAction ↥(Centralizer G a) (CosetFixedImage G H H' hpair a) where
  smul k r :=
    ⟨k • r.1, Exists.elim r.2 fun q hq =>
      ⟨k • q, (Subtype.ext (@Quotient.ind _ _
        (fun x : G ⧸ H =>
          Quotient.liftOn (k.1 • x) (fun u : G => (u : G ⧸ H'))
            (fun _ _ h => QuotientGroup.eq.mpr (hpair.1 (QuotientGroup.leftRel_apply.mp h))) =
          k.1 • Quotient.liftOn x (fun u : G => (u : G ⧸ H'))
            (fun _ _ h => QuotientGroup.eq.mpr (hpair.1 (QuotientGroup.leftRel_apply.mp h))))
        (fun _ => rfl) q.1)).trans (congrArg (k • ·) hq)⟩⟩
  one_smul r := Subtype.ext (one_smul _ r.1)
  mul_smul k₁ k₂ r := Subtype.ext (mul_smul k₁ k₂ r.1)

/-- Lusztig's `Z_G(a)`-representation `S_{H, H', a} = im(ℂ[(G/H)^a] → ℂ[(G/H')^a])` defined by the
natural projection `(G/H)^a → (G/H')^a` for a normal subgroup pair `H ⊴ H' ≤ G` (G. Lusztig,
Represent. Theory 23 (2019), Section 0.2(b)). -/
noncomputable def lusztigCosetImageRep (G : Type) [Group G] [Fintype G]
    (H H' : Subgroup G) (hpair : IsNormalPair H H') (a : G) :
    ComplexRep ↥(Centralizer G a) :=
  permRep ↥(Centralizer G a) (CosetFixedImage G H H' hpair a)

/-- Multiplicity `N_{H, H', (a, ρ)} = ⟨ρ, im(ℂ[(G/H)^a] → ℂ[(G/H')^a])⟩_{Z_G(a)} ∈ ℕ` of the simple
module `V_{a, ρ}` in Lusztig's new module attached to a normal pair `H ⊴ H' ≤ G` (G. Lusztig,
Represent. Theory 23 (2019), Section 0.2(b), and arXiv:2510.21499, Sections 0.2, 6.3, 7.5). -/
noncomputable def lusztigMultiplicity (G : Type) [Group G] [Fintype G]
    (H H' : Subgroup G) (hpair : IsNormalPair H H') (p : LusztigPair G) : ℕ :=
  p.2.multiplicity (lusztigCosetImageRep G H H' hpair p.1.rep)

/-- Exact character formula for `im(ℂ[(G/H)^a] → ℂ[(G/H')^a])` when `H ⊴ H' ≤ G`:
`|H'| * χ(z) = #{u ∈ G | u⁻¹ a u ∈ H ∧ u⁻¹ z u ∈ H'}` for every `z ∈ Z_G(a)`. -/
private lemma lusztigCosetImageRep_character {G : Type} [Group G] [Fintype G]
    (H H' : Subgroup G) [Fintype ↥H'] [DecidablePred (· ∈ H)] [DecidablePred (· ∈ H')]
    (hpair : IsNormalPair H H') (a : G) (z : ↥(Centralizer G a)) :
    (lusztigCosetImageRep G H H' hpair a).character z =
      (Fintype.card ↥H' : ℂ)⁻¹ *
        ((Finset.univ.filter fun u : G => u⁻¹ * a * u ∈ H ∧ u⁻¹ * z.1 * u ∈ H').card : ℂ) := by
  classical
  let Im := CosetFixedImage G H H' hpair a
  have hq_iff : ∀ (K : Subgroup G) (g u : G),
      g • (u : G ⧸ K) = (u : G ⧸ K) ↔ u⁻¹ * g * u ∈ K := fun K g u => by
    change ((g * u : G) : G ⧸ K) = (u : G ⧸ K) ↔ u⁻¹ * g * u ∈ K
    rw [QuotientGroup.eq]
    have hinv : (g * u)⁻¹ * u = (u⁻¹ * g * u)⁻¹ := by group
    rw [hinv, Subgroup.inv_mem_iff]
  have hmem_iff : ∀ u : G,
      (∃ (hq' : a • (u : G ⧸ H') = (u : G ⧸ H')) (q : FixedPt (G ⧸ H) a),
        cosetFixedMap hpair.1 a q = ⟨(u : G ⧸ H'), hq'⟩) ↔ u⁻¹ * a * u ∈ H := fun u => by
    refine ⟨fun ⟨_, q, hq⟩ => ?_, fun hu =>
      ⟨(hq_iff H' a u).mpr (hpair.1 hu), ⟨(u : G ⧸ H), (hq_iff H a u).mpr hu⟩, rfl⟩⟩
    rcases q with ⟨q₁, hq₁⟩
    refine Quotient.inductionOn q₁ (fun v hv hqv => ?_) hq₁ hq
    have hvH : v⁻¹ * a * v ∈ H := (hq_iff H a v).mp hv
    have hvu : v⁻¹ * u ∈ H' := QuotientGroup.eq.mp (congrArg Subtype.val hqv)
    have hc : u⁻¹ * a * u = (v⁻¹ * u)⁻¹ * (v⁻¹ * a * v) * (v⁻¹ * u) := by group
    rw [hc]
    simpa only [inv_inv] using hpair.2 (v⁻¹ * a * v) hvH (v⁻¹ * u)⁻¹ (H'.inv_mem hvu)
  rw [lusztigCosetImageRep, permRep_character]
  let fixIm := Finset.univ.filter fun r : Im => z • r = r
  let goodG := Finset.univ.filter fun u : G => u⁻¹ * a * u ∈ H ∧ u⁻¹ * z.1 * u ∈ H'
  have hcount : goodG.card = fixIm.card * Fintype.card ↥H' := by
    have hfib : goodG.card =
        ∑ r ∈ fixIm, (goodG.filter fun u : G => (u : G ⧸ H') = r.1.1).card := by
      refine (Finset.card_eq_sum_card_fiberwise (f := fun u : G => (u : G ⧸ H'))
        (t := fixIm.image fun r : Im => r.1.1) fun u hu => ?_).trans
        (Finset.sum_image fun _ _ _ _ h => Subtype.ext (Subtype.ext h))
      rcases (Finset.mem_filter.mp hu).2 with ⟨haH, hzH'⟩
      exact Finset.mem_image.mpr ⟨⟨⟨(u : G ⧸ H'), (hq_iff H' a u).mpr (hpair.1 haH)⟩,
        ((hmem_iff u).mpr haH).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Subtype.ext (Subtype.ext ((hq_iff H' z.1 u).mpr hzH'))⟩, rfl⟩
    have hfcard : ∀ r ∈ fixIm,
        (goodG.filter fun u : G => (u : G ⧸ H') = r.1.1).card = Fintype.card ↥H' := by
      rintro r hr
      have hzr : z.1 • r.1.1 = r.1.1 :=
        congrArg (fun t : FixedPt (G ⧸ H') a => t.1)
          (congrArg Subtype.val (Finset.mem_filter.mp hr).2)
      rcases r with ⟨⟨q', hq'⟩, hex⟩
      refine Quotient.inductionOn q' (fun u₀ hq₀ hex₀ hzr₀ => ?_) hq' hex hzr
      have hu₀a : u₀⁻¹ * a * u₀ ∈ H := (hmem_iff u₀).mp ⟨hq₀, hex₀⟩
      have hu₀z : u₀⁻¹ * z.1 * u₀ ∈ H' := (hq_iff H' z.1 u₀).mp hzr₀
      rw [← Finset.card_univ]
      refine Finset.card_bij
        (fun u hu => ⟨u₀⁻¹ * u, QuotientGroup.eq.mp (Finset.mem_filter.mp hu).2.symm⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => mul_left_cancel (congrArg Subtype.val h))
        (fun k _ => ⟨u₀ * k.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ?_, ?_⟩, QuotientGroup.eq.mpr (by simp [k.2])⟩,
          Subtype.ext (inv_mul_cancel_left u₀ k.1)⟩)
      · have h1 : (u₀ * k.1)⁻¹ * a * (u₀ * k.1) = k.1⁻¹ * (u₀⁻¹ * a * u₀) * k.1 := by group
        rw [h1]
        simpa only [inv_inv] using hpair.2 (u₀⁻¹ * a * u₀) hu₀a k.1⁻¹ (H'.inv_mem k.2)
      · have h1 : (u₀ * k.1)⁻¹ * z.1 * (u₀ * k.1) = k.1⁻¹ * (u₀⁻¹ * z.1 * u₀) * k.1 := by group
        rw [h1]; exact H'.mul_mem (H'.mul_mem (H'.inv_mem k.2) hu₀z) k.2
    rw [hfib, Finset.sum_congr rfl hfcard, Finset.sum_const, smul_eq_mul]
  have hH'0 : (Fintype.card ↥H' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  change (fixIm.card : ℂ) = (Fintype.card ↥H' : ℂ)⁻¹ * (goodG.card : ℂ)
  rw [hcount, Nat.cast_mul, mul_comm (fixIm.card : ℂ), ← mul_assoc, inv_mul_cancel₀ hH'0, one_mul]

/-- Lusztig's new `ℂ ⊗_ℤ K_G(X × X)`-module `E_{H, H'}(X) = ⊕_{(a, ρ) ∈ M(G)} V_{a, ρ}^{⊕ N}`
attached to a normal subgroup pair `H ⊴ H' ≤ G`, with multiplicity
`N = ⟨ρ, im(ℂ[(G/H)^a] → ℂ[(G/H')^a])⟩_{Z_G(a)}` (G. Lusztig, Represent. Theory 23 (2019),
Section 0.2(b), and arXiv:2510.21499, Sections 0.2, 6.3, 7.5). -/
def LusztigNewModule (G X : Type) [Group G] [Fintype G] [Fintype X] [MulAction G X]
    (H H' : Subgroup G) (hpair : IsNormalPair H H') : Type 1 :=
  ∀ p : LusztigPair G, Fin (lusztigMultiplicity G H H' hpair p) → simpleKGModuleSpace G X p

noncomputable instance lusztigNewModuleAddCommGroup (G X : Type) [Group G] [Fintype G]
    [Fintype X] [MulAction G X] (H H' : Subgroup G) (hpair : IsNormalPair H H') :
    AddCommGroup (LusztigNewModule G X H H' hpair) :=
  @Pi.addCommGroup (LusztigPair G)
    (fun p => Fin (lusztigMultiplicity G H H' hpair p) → simpleKGModuleSpace G X p)
    fun _ => inferInstance

noncomputable instance lusztigNewModuleComplex (G X : Type) [Group G] [Fintype G] [Fintype X]
    [MulAction G X] (H H' : Subgroup G) (hpair : IsNormalPair H H') :
    Module ℂ (LusztigNewModule G X H H' hpair) :=
  @Pi.module (LusztigPair G)
    (fun p => Fin (lusztigMultiplicity G H H' hpair p) → simpleKGModuleSpace G X p) ℂ _
    (fun _ => inferInstance) fun _ => inferInstance

noncomputable instance lusztigNewModuleFinite (G X : Type) [Group G] [Fintype G] [Fintype X]
    [MulAction G X] (H H' : Subgroup G) (hpair : IsNormalPair H H') :
    Module.Finite ℂ (LusztigNewModule G X H H' hpair) :=
  inferInstanceAs (Module.Finite ℂ
    (∀ p : LusztigPair G, Fin (lusztigMultiplicity G H H' hpair p) → simpleKGModuleSpace G X p))

noncomputable instance lusztigNewModuleKG (G X : Type) [Group G] [Fintype G] [Fintype X]
    [MulAction G X] (H H' : Subgroup G) (hpair : IsNormalPair H H') :
    Module (KGAlgebra G X) (LusztigNewModule G X H H' hpair) where
  smul t f p i := simpleKGAlgHom G X p t (f p i)
  one_smul f := funext fun p => funext fun i =>
    LinearMap.congr_fun (map_one (simpleKGAlgHom G X p)) (f p i)
  mul_smul t₁ t₂ f := funext fun p => funext fun i =>
    LinearMap.congr_fun (map_mul (simpleKGAlgHom G X p) t₁ t₂) (f p i)
  smul_zero t := funext fun p => funext fun _ => map_zero (simpleKGAlgHom G X p t)
  smul_add t f₁ f₂ := funext fun p => funext fun i =>
    map_add (simpleKGAlgHom G X p t) (f₁ p i) (f₂ p i)
  add_smul t₁ t₂ f := funext fun p => funext fun i =>
    LinearMap.congr_fun (map_add (simpleKGAlgHom G X p) t₁ t₂) (f p i)
  zero_smul f := funext fun p => funext fun i =>
    LinearMap.congr_fun (map_zero (simpleKGAlgHom G X p)) (f p i)

noncomputable instance lusztigNewModuleTower (G X : Type) [Group G] [Fintype G] [Fintype X]
    [MulAction G X] (H H' : Subgroup G) (hpair : IsNormalPair H H') :
    IsScalarTower ℂ (KGAlgebra G X) (LusztigNewModule G X H H' hpair) :=
  ⟨fun c t f => funext fun p => funext fun i =>
    LinearMap.congr_fun (map_smul (simpleKGAlgHom G X p) c t) (f p i)⟩

/-- Exact dimension formula for `E_{H, H'}(X)`. -/
theorem finrank_lusztigNewModule (G X : Type) [Group G] [Fintype G] [Fintype X] [MulAction G X]
    (H H' : Subgroup G) (hpair : IsNormalPair H H') :
    Module.finrank ℂ (LusztigNewModule G X H H' hpair) =
      ∑ p : LusztigPair G,
        lusztigMultiplicity G H H' hpair p * Module.finrank ℂ (simpleKGModuleSpace G X p) := by
  unfold LusztigNewModule
  rw [Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun p _ => by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, smul_eq_mul]

private lemma trace_lusztigNewModule_classOf {G X : Type} [Group G] [Fintype G] [Fintype X]
    [MulAction G X] (H H' : Subgroup G) (hpair : IsNormalPair H H')
    (V : EquivBundle G (X × X)) :
    LinearMap.trace ℂ (LusztigNewModule G X H H' hpair)
      (DistribSMul.toLinearMap ℂ (LusztigNewModule G X H H' hpair) (KGAlgebra.classOf V)) =
      ∑ p : LusztigPair G, (lusztigMultiplicity G H H' hpair p : ℂ) *
        LinearMap.trace ℂ (simpleKGModuleSpace G X p)
          (simpleKGAlgHom G X p (KGAlgebra.classOf V)) := by
  classical
  have h1 := trace_shiftedPi
    (fun p : LusztigPair G =>
      Fin (lusztigMultiplicity G H H' hpair p) → simpleKGModuleSpace G X p) id
    (fun p =>
      { toFun := fun g i => simpleKGAlgHom G X p (KGAlgebra.classOf V) (g i)
        map_add' := fun g₁ g₂ => funext fun i => map_add _ (g₁ i) (g₂ i)
        map_smul' := fun c g => funext fun i => map_smul _ c (g i) })
  refine h1.trans (Finset.sum_congr rfl fun p _ => ?_)
  have hp : id p = p := rfl
  rw [dif_pos hp]
  have h2 := trace_shiftedPi
    (fun _ : Fin (lusztigMultiplicity G H H' hpair p) => simpleKGModuleSpace G X p) id
    (fun _ => simpleKGAlgHom G X p (KGAlgebra.classOf V))
  refine h2.trans ?_
  have h3 : ∀ i : Fin (lusztigMultiplicity G H H' hpair p),
      (if h : id i = i then
        LinearMap.trace ℂ (simpleKGModuleSpace G X p)
          ((simpleKGAlgHom G X p (KGAlgebra.classOf V)).comp
            (depLinearCast (fun _ => simpleKGModuleSpace G X p) h.symm).toLinearMap)
      else 0) =
      LinearMap.trace ℂ (simpleKGModuleSpace G X p)
        (simpleKGAlgHom G X p (KGAlgebra.classOf V)) := fun i => by
    have hi : id i = i := rfl; rw [dif_pos hi]; exact congrArg _ (LinearMap.comp_id _)
  exact (Finset.sum_congr rfl fun i _ => h3 i).trans (by simp)

/-- Left convolution action `K_G(X × X) →+* End_ℤ(K_H(X))` for any subgroup `H ≤ G`. -/
private noncomputable def khConvActHom (G X : Type) [Group G] [Fintype G] [Fintype X]
    [MulAction G X] (H : Subgroup G) :
    KGRing G X →+ KGGroup ↥H X →+ KGGroup ↥H X := by
  let freeAct : FreeAbelianGroup (Quotient (bundleSetoid G (X × X))) →+
      FreeAbelianGroup (Quotient (bundleSetoid ↥H X)) →+ KGGroup ↥H X :=
    FreeAbelianGroup.lift fun qV =>
      FreeAbelianGroup.lift fun qF =>
        Quotient.liftOn₂ qV qF (fun V F => KGGroup.classOf (V.convAct H F))
          fun V₁ F₁ V₂ F₂ ⟨eV⟩ ⟨eF⟩ =>
          kgGroup_classOf_equiv
            { app := fun x => LinearEquiv.piCongrRight fun y =>
                TensorProduct.congr (eV.app (x, y)) (eF.app y)
              comm := fun h x x' hx f => funext fun y => by
                have htc :
                  (TensorProduct.congr (eV.app (x', y)) (eF.app y)).toLinearMap.comp
                    (TensorProduct.map
                      (V₁.transport h.1 (x, h⁻¹ • y) (x', y) (Prod.ext hx (smul_inv_smul h y)))
                      (F₁.transport h (h⁻¹ • y) y (smul_inv_smul h y))) =
                  (TensorProduct.map
                      (V₂.transport h.1 (x, h⁻¹ • y) (x', y) (Prod.ext hx (smul_inv_smul h y)))
                      (F₂.transport h (h⁻¹ • y) y (smul_inv_smul h y))).comp
                    (TensorProduct.congr (eV.app (x, h⁻¹ • y)) (eF.app (h⁻¹ • y))).toLinearMap := by
                  ext v w
                  exact congrArg₂ (· ⊗ₜ[ℂ] ·) (eV.comm h.1 _ _ _ v) (eF.comm h _ _ _ w)
                exact LinearMap.congr_fun htc (f (h⁻¹ • y)) }
  have hkillR : ∀ qV, kgRelSubgroup ↥H X ≤ (freeAct qV).ker := by
    intro qV
    unfold kgRelSubgroup; rw [AddSubgroup.closure_le]
    rintro _ ⟨F₁, F₂, F₃, hses, rfl⟩
    rcases bundle_shortExact_splits hses with ⟨eF⟩
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, map_sub]
    let rHom : FreeAbelianGroup (Quotient (bundleSetoid G (X × X))) →+ KGGroup ↥H X :=
      { toFun := fun a =>
          freeAct a (FreeAbelianGroup.of (Quotient.mk _ F₂)) -
          freeAct a (FreeAbelianGroup.of (Quotient.mk _ F₁)) -
          freeAct a (FreeAbelianGroup.of (Quotient.mk _ F₃))
        map_zero' := by rw [map_zero]; simp
        map_add' := fun a b => by rw [map_add]; simp only [AddMonoidHom.add_apply]; abel }
    have hr0 : rHom = 0 := freeAbGrp_ext fun q => Quotient.inductionOn q fun V => by
      change KGGroup.classOf (V.convAct H F₂) - KGGroup.classOf (V.convAct H F₁) -
        KGGroup.classOf (V.convAct H F₃) = 0
      have he : EquivBundleEquiv (V.convAct H F₂)
          ((V.convAct H F₁).directSum (V.convAct H F₃)) :=
        { app := fun x =>
            (LinearEquiv.piCongrRight fun y =>
              (TensorProduct.congr (LinearEquiv.refl ℂ (V.fiber (x, y))) (eF.app y)).trans
                (tensorProdRight (V.fiber (x, y)) (F₁.fiber y) (F₃.fiber y))).trans
              (piProdSplit (fun y => V.fiber (x, y) ⊗[ℂ] F₁.fiber y)
                (fun y => V.fiber (x, y) ⊗[ℂ] F₃.fiber y))
          comm := fun h x x' hx f => by
            have hcell : ∀ y : X,
                ∀ z : V.fiber (x, h⁻¹ • y) ⊗[ℂ] F₂.fiber (h⁻¹ • y),
                let d := tensorProdRight _ _ _
                  (TensorProduct.congr (LinearEquiv.refl ℂ _) (eF.app (h⁻¹ • y)) z)
                tensorProdRight _ _ _
                  (TensorProduct.congr (LinearEquiv.refl ℂ _) (eF.app y)
                    (TensorProduct.map
                      (V.transport h.1 (x, h⁻¹ • y) (x', y) (Prod.ext hx (smul_inv_smul h y)))
                      (F₂.transport h (h⁻¹ • y) y (smul_inv_smul h y)) z)) =
                (TensorProduct.map
                    (V.transport h.1 (x, h⁻¹ • y) (x', y) (Prod.ext hx (smul_inv_smul h y)))
                    (F₁.transport h (h⁻¹ • y) y (smul_inv_smul h y)) d.1,
                  TensorProduct.map
                    (V.transport h.1 (x, h⁻¹ • y) (x', y) (Prod.ext hx (smul_inv_smul h y)))
                    (F₃.transport h (h⁻¹ • y) y (smul_inv_smul h y)) d.2) := fun y z => by
              let pxy : (h.1 : G) • (x, h⁻¹ • y) = (x', y) := Prod.ext hx (smul_inv_smul h y)
              let py : h • (h⁻¹ • y) = y := smul_inv_smul h y
              let Lmap : V.fiber (x, h⁻¹ • y) ⊗[ℂ] F₂.fiber (h⁻¹ • y) →ₗ[ℂ]
                  (V.fiber (x', y) ⊗[ℂ] F₁.fiber y) × (V.fiber (x', y) ⊗[ℂ] F₃.fiber y) :=
                (tensorProdRight (V.fiber (x', y)) (F₁.fiber y) (F₃.fiber y)).toLinearMap.comp
                  ((TensorProduct.congr (LinearEquiv.refl ℂ (V.fiber (x', y)))
                    (eF.app y)).toLinearMap.comp
                      (TensorProduct.map (V.transport h.1 _ _ pxy) (F₂.transport h _ _ py)))
              let Rmap : V.fiber (x, h⁻¹ • y) ⊗[ℂ] F₂.fiber (h⁻¹ • y) →ₗ[ℂ]
                  (V.fiber (x', y) ⊗[ℂ] F₁.fiber y) × (V.fiber (x', y) ⊗[ℂ] F₃.fiber y) :=
                (LinearMap.prodMap
                  (TensorProduct.map (V.transport h.1 _ _ pxy) (F₁.transport h _ _ py))
                  (TensorProduct.map (V.transport h.1 _ _ pxy) (F₃.transport h _ _ py))).comp
                  ((tensorProdRight (V.fiber (x, h⁻¹ • y)) (F₁.fiber (h⁻¹ • y))
                    (F₃.fiber (h⁻¹ • y))).toLinearMap.comp
                    (TensorProduct.congr (LinearEquiv.refl ℂ (V.fiber (x, h⁻¹ • y)))
                      (eF.app (h⁻¹ • y))).toLinearMap)
              change Lmap z = Rmap z
              refine LinearMap.congr_fun (TensorProduct.ext' fun v w => ?_) z
              have hcm := eF.comm h (h⁻¹ • y) y (smul_inv_smul h y) w
              exact Prod.ext (congrArg (V.transport h.1 _ _ _ v ⊗ₜ[ℂ] ·) (congrArg Prod.fst hcm))
                (congrArg (V.transport h.1 _ _ _ v ⊗ₜ[ℂ] ·) (congrArg Prod.snd hcm))
            exact Prod.ext (funext fun y => congrArg Prod.fst (hcell y (f (h⁻¹ • y))))
              (funext fun y => congrArg Prod.snd (hcell y (f (h⁻¹ • y)))) }
      rw [kgGroup_classOf_equiv he, kgGroup_classOf_directSum]; abel
    exact (DFunLike.congr_fun hr0 qV : rHom qV = 0)
  let step1 : FreeAbelianGroup (Quotient (bundleSetoid G (X × X))) →+
      KGGroup ↥H X →+ KGGroup ↥H X :=
    { toFun := fun qV => QuotientAddGroup.lift (kgRelSubgroup ↥H X) (freeAct qV) (hkillR qV)
      map_zero' := AddMonoidHom.ext fun z => QuotientAddGroup.induction_on z fun _ => rfl
      map_add' := fun a b => AddMonoidHom.ext fun z =>
        QuotientAddGroup.induction_on z fun q => by
          change freeAct (a + b) q = freeAct a q + freeAct b q
          rw [map_add]; rfl }
  have hkillL : kgRelSubgroup G (X × X) ≤ step1.ker := by
    unfold kgRelSubgroup; rw [AddSubgroup.closure_le]
    rintro _ ⟨V₁, V₂, V₃, hses, rfl⟩
    rcases bundle_shortExact_splits hses with ⟨eV⟩
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, map_sub]
    refine AddMonoidHom.ext fun z => QuotientAddGroup.induction_on z fun fF => ?_
    let mkH : FreeAbelianGroup (Quotient (bundleSetoid ↥H X)) →+ KGGroup ↥H X :=
      QuotientAddGroup.mk' (kgRelSubgroup ↥H X)
    let lHom : KGGroup ↥H X →+ KGGroup ↥H X :=
      step1 (FreeAbelianGroup.of (Quotient.mk _ V₂)) -
      step1 (FreeAbelianGroup.of (Quotient.mk _ V₁)) -
      step1 (FreeAbelianGroup.of (Quotient.mk _ V₃))
    have hl0 : lHom.comp mkH = 0 := freeAbGrp_ext fun q => Quotient.inductionOn q fun F => by
      change KGGroup.classOf (V₂.convAct H F) - KGGroup.classOf (V₁.convAct H F) -
        KGGroup.classOf (V₃.convAct H F) = 0
      have he : EquivBundleEquiv (V₂.convAct H F)
          ((V₁.convAct H F).directSum (V₃.convAct H F)) :=
        { app := fun x =>
            (LinearEquiv.piCongrRight fun y =>
              (TensorProduct.congr (eV.app (x, y)) (LinearEquiv.refl ℂ (F.fiber y))).trans
                (tensorProdLeft (V₁.fiber (x, y)) (V₃.fiber (x, y)) (F.fiber y))).trans
              (piProdSplit (fun y => V₁.fiber (x, y) ⊗[ℂ] F.fiber y)
                (fun y => V₃.fiber (x, y) ⊗[ℂ] F.fiber y))
          comm := fun h x x' hx f => by
            have hcell : ∀ y : X,
                ∀ z : V₂.fiber (x, h⁻¹ • y) ⊗[ℂ] F.fiber (h⁻¹ • y),
                let d := tensorProdLeft _ _ _
                  (TensorProduct.congr (eV.app (x, h⁻¹ • y)) (LinearEquiv.refl ℂ _) z)
                tensorProdLeft _ _ _
                  (TensorProduct.congr (eV.app (x', y)) (LinearEquiv.refl ℂ _)
                    (TensorProduct.map
                      (V₂.transport h.1 (x, h⁻¹ • y) (x', y) (Prod.ext hx (smul_inv_smul h y)))
                      (F.transport h (h⁻¹ • y) y (smul_inv_smul h y)) z)) =
                (TensorProduct.map
                    (V₁.transport h.1 (x, h⁻¹ • y) (x', y) (Prod.ext hx (smul_inv_smul h y)))
                    (F.transport h (h⁻¹ • y) y (smul_inv_smul h y)) d.1,
                  TensorProduct.map
                    (V₃.transport h.1 (x, h⁻¹ • y) (x', y) (Prod.ext hx (smul_inv_smul h y)))
                    (F.transport h (h⁻¹ • y) y (smul_inv_smul h y)) d.2) := fun y z => by
              let pxy : (h.1 : G) • (x, h⁻¹ • y) = (x', y) := Prod.ext hx (smul_inv_smul h y)
              let py : h • (h⁻¹ • y) = y := smul_inv_smul h y
              let Lmap : V₂.fiber (x, h⁻¹ • y) ⊗[ℂ] F.fiber (h⁻¹ • y) →ₗ[ℂ]
                  (V₁.fiber (x', y) ⊗[ℂ] F.fiber y) × (V₃.fiber (x', y) ⊗[ℂ] F.fiber y) :=
                (tensorProdLeft (V₁.fiber (x', y)) (V₃.fiber (x', y)) (F.fiber y)).toLinearMap.comp
                  ((TensorProduct.congr (eV.app (x', y))
                    (LinearEquiv.refl ℂ (F.fiber y))).toLinearMap.comp
                      (TensorProduct.map (V₂.transport h.1 _ _ pxy) (F.transport h _ _ py)))
              let Rmap : V₂.fiber (x, h⁻¹ • y) ⊗[ℂ] F.fiber (h⁻¹ • y) →ₗ[ℂ]
                  (V₁.fiber (x', y) ⊗[ℂ] F.fiber y) × (V₃.fiber (x', y) ⊗[ℂ] F.fiber y) :=
                (LinearMap.prodMap
                  (TensorProduct.map (V₁.transport h.1 _ _ pxy) (F.transport h _ _ py))
                  (TensorProduct.map (V₃.transport h.1 _ _ pxy) (F.transport h _ _ py))).comp
                  ((tensorProdLeft (V₁.fiber (x, h⁻¹ • y)) (V₃.fiber (x, h⁻¹ • y))
                    (F.fiber (h⁻¹ • y))).toLinearMap.comp
                    (TensorProduct.congr (eV.app (x, h⁻¹ • y))
                      (LinearEquiv.refl ℂ (F.fiber (h⁻¹ • y)))).toLinearMap)
              change Lmap z = Rmap z
              refine LinearMap.congr_fun (TensorProduct.ext' fun v w => ?_) z
              have hcm := eV.comm h.1 (x, h⁻¹ • y) (x', y) (Prod.ext hx (smul_inv_smul h y)) v
              exact Prod.ext (congrArg (· ⊗ₜ[ℂ] F.transport h _ _ _ w) (congrArg Prod.fst hcm))
                (congrArg (· ⊗ₜ[ℂ] F.transport h _ _ _ w) (congrArg Prod.snd hcm))
            exact Prod.ext (funext fun y => congrArg Prod.fst (hcell y (f (h⁻¹ • y))))
              (funext fun y => congrArg Prod.snd (hcell y (f (h⁻¹ • y)))) }
      rw [kgGroup_classOf_equiv he, kgGroup_classOf_directSum]; abel
    exact DFunLike.congr_fun hl0 fF
  exact QuotientAddGroup.lift (kgRelSubgroup G (X × X)) step1 hkillL

/-- Convolution action of `K_G(X × X)` on `K_H(X)` is unital and associative:
`[1_X] • [F] = [F]` and `([V] * [W]) • [F] = [V] • ([W] • [F])`. -/
private lemma khConvActHom_classOf (G X : Type) [Group G] [Fintype G] [Fintype X]
    [MulAction G X] (H : Subgroup G) (V : EquivBundle G (X × X)) (F : EquivBundle ↥H X) :
    khConvActHom G X H (KGRing.classOf V) (KGGroup.classOf F) =
      KGGroup.classOf (V.convAct H F) := by
  have h1 : ∀ (φ : Quotient (bundleSetoid G (X × X)) →
        Quotient (bundleSetoid ↥H X) → KGGroup ↥H X)
      (qV : Quotient (bundleSetoid G (X × X))) (qF : Quotient (bundleSetoid ↥H X)),
      (FreeAbelianGroup.lift (fun a => FreeAbelianGroup.lift (φ a))
        (FreeAbelianGroup.of qV)) (FreeAbelianGroup.of qF) = φ qV qF := fun φ qV qF => by
    rw [FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of]
  exact h1 _ (Quotient.mk (bundleSetoid G (X × X)) V) (Quotient.mk (bundleSetoid ↥H X) F)

private lemma khConvAct_one_and_mul {G X : Type} [Group G] [Fintype G] [Fintype X] [MulAction G X]
    (H : Subgroup G) :
    (∀ u : KGGroup ↥H X, khConvActHom G X H 1 u = u) ∧
    (∀ (r₁ r₂ : KGRing G X) (u : KGGroup ↥H X),
      khConvActHom G X H (r₁ * r₂) u =
        khConvActHom G X H r₁ (khConvActHom G X H r₂ u)) := by
  classical
  let mkG : FreeAbelianGroup (Quotient (bundleSetoid G (X × X))) →+ KGRing G X :=
    QuotientAddGroup.mk' (kgRelSubgroup G (X × X))
  let mkH : FreeAbelianGroup (Quotient (bundleSetoid ↥H X)) →+ KGGroup ↥H X :=
    QuotientAddGroup.mk' (kgRelSubgroup ↥H X)
  have hone : ∀ F : EquivBundle ↥H X,
      KGGroup.classOf ((EquivBundle.diagonal G X).convAct H F) = KGGroup.classOf F := fun F => by
    let eL : ∀ x : X, (PLift (x = x) → ℂ) ⊗[ℂ] F.fiber x ≃ₗ[ℂ] F.fiber x := fun x =>
      (TensorProduct.congr (pliftFunTrueEquiv (rfl : x = x))
        (LinearEquiv.refl ℂ (F.fiber x))).trans (TensorProduct.lid ℂ (F.fiber x))
    refine kgGroup_classOf_equiv
      { app := fun x =>
          { toFun := fun f => eL x (f x)
            invFun := fun v y => if h : x = y then
                depLinearCast
                  (fun z => (EquivBundle.diagonal G X).fiber (x, z) ⊗[ℂ] F.fiber z) h
                  ((eL x).symm v)
              else 0
            left_inv := fun f => funext fun y => by
              dsimp only
              by_cases h : x = y
              · cases h; rw [dif_pos rfl]; exact (eL x).symm_apply_apply (f x)
              · rw [dif_neg h]
                exact TensorProduct.inductionOn (f y)
                  (fun k _ => by
                    have hk : k = 0 := funext fun ⟨hp⟩ => False.elim (h hp)
                    rw [hk]; simp)
                  (fun _ _ h₁ h₂ => by rw [← h₁, ← h₂, add_zero])
            right_inv := fun v => by
              dsimp only; rw [dif_pos rfl]; exact (eL x).apply_symm_apply v
            map_add' := fun f₁ f₂ => map_add (eL x) (f₁ x) (f₂ x)
            map_smul' := fun c f => map_smul (eL x) c (f x) }
        comm := fun h x x' hx f => by
          have hy : h⁻¹ • x' = x := inv_smul_eq_iff.mpr hx.symm
          have hstep : ∀ (y : X) (hyx : y = x) (hyG : h.1 • y = x') (hyH : h • y = x'),
              ∀ fy : (EquivBundle.diagonal G X).fiber (x, y) ⊗[ℂ] F.fiber y,
              eL x' (TensorProduct.map
                ((EquivBundle.diagonal G X).transport h.1 (x, y) (x', x') (Prod.ext hx hyG))
                (F.transport h y x' hyH) fy) =
              F.transport h x x' hx (eL x (depLinearCast
                (fun z => (EquivBundle.diagonal G X).fiber (x, z) ⊗[ℂ] F.fiber z)
                hyx fy)) := by
            intro y hyx; cases hyx; intro hyG hyH fx
            have hL : (eL x').toLinearMap.comp (TensorProduct.map
                ((EquivBundle.diagonal G X).transport h.1 (x, x) (x', x') (Prod.ext hx hyG))
                (F.transport h x x' hyH)) =
              (F.transport h x x' hx).comp (eL x).toLinearMap := TensorProduct.ext' fun k v =>
                (map_smul (F.transport h x x' hx) (k ⟨rfl⟩) v).symm
            exact LinearMap.congr_fun hL fx
          have hfx : depLinearCast
              (fun z => (EquivBundle.diagonal G X).fiber (x, z) ⊗[ℂ] F.fiber z)
              hy (f (h⁻¹ • x')) = f x := by
            have hd : ∀ (y : X) (p : y = x),
                depLinearCast (fun z => (EquivBundle.diagonal G X).fiber (x, z) ⊗[ℂ] F.fiber z)
                  p (f y) = f x := by rintro _ rfl; rfl
            exact hd _ hy
          have hs := hstep (h⁻¹ • x') hy (smul_inv_smul h.1 x') (smul_inv_smul h x')
            (f (h⁻¹ • x'))
          rw [hfx] at hs; exact hs }
  have hmul : ∀ (V W : EquivBundle G (X × X)) (F : EquivBundle ↥H X),
      KGGroup.classOf ((V.conv W).convAct H F) =
        KGGroup.classOf (V.convAct H (W.convAct H F)) := fun V W F => by
    let curL : ∀ x : X,
        (∀ z y : X, (V.fiber (x, y) ⊗[ℂ] W.fiber (y, z)) ⊗[ℂ] F.fiber z) ≃ₗ[ℂ]
          (∀ q : X × X, (V.fiber (x, q.1) ⊗[ℂ] W.fiber (q.1, q.2)) ⊗[ℂ] F.fiber q.2) := fun _ =>
      { toFun := fun f q => f q.2 q.1, invFun := fun f z y => f (y, z),
        left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let curR : ∀ x : X,
        (∀ y z : X, V.fiber (x, y) ⊗[ℂ] (W.fiber (y, z) ⊗[ℂ] F.fiber z)) ≃ₗ[ℂ]
          (∀ q : X × X, V.fiber (x, q.1) ⊗[ℂ] (W.fiber (q.1, q.2) ⊗[ℂ] F.fiber q.2)) := fun _ =>
      { toFun := fun f q => f q.1 q.2, invFun := fun f y z => f (y, z),
        left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let leftE : ∀ x : X, ((V.conv W).convAct H F).fiber x ≃ₗ[ℂ]
        (∀ q : X × X, (V.fiber (x, q.1) ⊗[ℂ] W.fiber (q.1, q.2)) ⊗[ℂ] F.fiber q.2) := fun x =>
      (LinearEquiv.piCongrRight fun z =>
        tensorPiLeft (fun y => V.fiber (x, y) ⊗[ℂ] W.fiber (y, z)) (F.fiber z)).trans (curL x)
    let rightE : ∀ x : X, (V.convAct H (W.convAct H F)).fiber x ≃ₗ[ℂ]
        (∀ q : X × X, V.fiber (x, q.1) ⊗[ℂ] (W.fiber (q.1, q.2) ⊗[ℂ] F.fiber q.2)) := fun x =>
      (LinearEquiv.piCongrRight fun y =>
        tensorPiRight (V.fiber (x, y)) (fun z => W.fiber (y, z) ⊗[ℂ] F.fiber z)).trans (curR x)
    let midE : ∀ x : X,
        (∀ q : X × X, (V.fiber (x, q.1) ⊗[ℂ] W.fiber (q.1, q.2)) ⊗[ℂ] F.fiber q.2) ≃ₗ[ℂ]
          (∀ q : X × X, V.fiber (x, q.1) ⊗[ℂ] (W.fiber (q.1, q.2) ⊗[ℂ] F.fiber q.2)) := fun x =>
      LinearEquiv.piCongrRight fun q =>
        TensorProduct.assoc ℂ (V.fiber (x, q.1)) (W.fiber (q.1, q.2)) (F.fiber q.2)
    refine kgGroup_classOf_equiv
      { app := fun x => ((leftE x).trans (midE x)).trans (rightE x).symm
        comm := fun h x x' hx f => by
          apply (rightE x').injective
          simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
          funext ⟨y, z⟩
          have hl : (TensorProduct.map (LinearMap.proj y)
              (LinearMap.id : F.fiber z →ₗ[ℂ] F.fiber z)).comp
              (TensorProduct.map
                ((V.conv W).transport h.1 (x, h⁻¹ • z) (x', z)
                  (Prod.ext hx (smul_inv_smul h.1 z)))
                (F.transport h (h⁻¹ • z) z (smul_inv_smul h z))) =
            (TensorProduct.map
              (TensorProduct.map
                (V.transport h.1 (x, h⁻¹ • y) (x', y) (Prod.ext hx (smul_inv_smul h.1 y)))
                (W.transport h.1 (h⁻¹ • y, h⁻¹ • z) (y, z)
                  (Prod.ext (smul_inv_smul h.1 y) (smul_inv_smul h.1 z))))
              (F.transport h (h⁻¹ • z) z (smul_inv_smul h z))).comp
              (TensorProduct.map (LinearMap.proj (h⁻¹ • y)) LinearMap.id) := by
            ext vw s; rfl
          have hr : (TensorProduct.map
              (LinearMap.id : V.fiber (x', y) →ₗ[ℂ] V.fiber (x', y))
              (LinearMap.proj z)).comp
              (TensorProduct.map
                (V.transport h.1 (x, h⁻¹ • y) (x', y) (Prod.ext hx (smul_inv_smul h.1 y)))
                ((W.convAct H F).transport h (h⁻¹ • y) y (smul_inv_smul h y))) =
            (TensorProduct.map
              (V.transport h.1 (x, h⁻¹ • y) (x', y) (Prod.ext hx (smul_inv_smul h.1 y)))
              (TensorProduct.map
                (W.transport h.1 (h⁻¹ • y, h⁻¹ • z) (y, z)
                  (Prod.ext (smul_inv_smul h.1 y) (smul_inv_smul h.1 z)))
                (F.transport h (h⁻¹ • z) z (smul_inv_smul h z)))).comp
              (TensorProduct.map LinearMap.id (LinearMap.proj (h⁻¹ • z))) := by
            ext v ws; rfl
          have ha : (TensorProduct.assoc ℂ (V.fiber (x', y)) (W.fiber (y, z))
              (F.fiber z)).toLinearMap.comp
              (TensorProduct.map
                (TensorProduct.map
                  (V.transport h.1 (x, h⁻¹ • y) (x', y) (Prod.ext hx (smul_inv_smul h.1 y)))
                  (W.transport h.1 (h⁻¹ • y, h⁻¹ • z) (y, z)
                    (Prod.ext (smul_inv_smul h.1 y) (smul_inv_smul h.1 z))))
                (F.transport h (h⁻¹ • z) z (smul_inv_smul h z))) =
            (TensorProduct.map
              (V.transport h.1 (x, h⁻¹ • y) (x', y) (Prod.ext hx (smul_inv_smul h.1 y)))
              (TensorProduct.map
                (W.transport h.1 (h⁻¹ • y, h⁻¹ • z) (y, z)
                  (Prod.ext (smul_inv_smul h.1 y) (smul_inv_smul h.1 z)))
                (F.transport h (h⁻¹ • z) z (smul_inv_smul h z)))).comp
              (TensorProduct.assoc ℂ (V.fiber (x, h⁻¹ • y)) (W.fiber (h⁻¹ • y, h⁻¹ • z))
                (F.fiber (h⁻¹ • z))).toLinearMap := by
            ext v w s; rfl
          have hL1 := LinearMap.congr_fun hl (f (h⁻¹ • z))
          have hA := LinearMap.congr_fun ha
            ((TensorProduct.map (LinearMap.proj (h⁻¹ • y)) LinearMap.id) (f (h⁻¹ • z)))
          have hR1 := LinearMap.congr_fun hr
            (((rightE x).symm (midE x (leftE x f))) (h⁻¹ • y))
          have hmid : (TensorProduct.map LinearMap.id (LinearMap.proj (h⁻¹ • z)))
              (((rightE x).symm (midE x (leftE x f))) (h⁻¹ • y)) =
            (TensorProduct.assoc ℂ (V.fiber (x, h⁻¹ • y)) (W.fiber (h⁻¹ • y, h⁻¹ • z))
              (F.fiber (h⁻¹ • z)))
              ((TensorProduct.map (LinearMap.proj (h⁻¹ • y)) LinearMap.id) (f (h⁻¹ • z))) := by
            change rightE x ((rightE x).symm (midE x (leftE x f))) (h⁻¹ • y, h⁻¹ • z) = _
            rw [LinearEquiv.apply_symm_apply]; rfl
          exact (congrArg (TensorProduct.assoc ℂ _ _ _) hL1).trans
            (hA.trans ((congrArg _ hmid.symm).trans hR1.symm)) }
  refine ⟨fun u => QuotientAddGroup.induction_on u fun fF => ?_,
    fun r₁ r₂ u => QuotientAddGroup.induction_on r₁ fun f₁ =>
      QuotientAddGroup.induction_on r₂ fun f₂ =>
        QuotientAddGroup.induction_on u fun fF => ?_⟩
  · have he : (khConvActHom G X H 1).comp mkH = mkH :=
      freeAbGrp_ext fun q => Quotient.inductionOn q fun F => hone F
    exact DFunLike.congr_fun he fF
  · have hstep1 : ∀ V W : EquivBundle G (X × X),
        khConvActHom G X H (KGRing.classOf V * KGRing.classOf W) (mkH fF) =
          khConvActHom G X H (KGRing.classOf V)
            (khConvActHom G X H (KGRing.classOf W) (mkH fF)) := fun V W => by
      rw [KGRing.classOf_mul]
      have he : (khConvActHom G X H (KGRing.classOf (V.conv W))).comp mkH =
          ((khConvActHom G X H (KGRing.classOf V)).comp
            (khConvActHom G X H (KGRing.classOf W))).comp mkH :=
        freeAbGrp_ext fun q => Quotient.inductionOn q fun F => by exact hmul V W F
      exact DFunLike.congr_fun he fF
    have hstep2 : ∀ V : EquivBundle G (X × X),
        khConvActHom G X H (KGRing.classOf V * mkG f₂) (mkH fF) =
          khConvActHom G X H (KGRing.classOf V) (khConvActHom G X H (mkG f₂) (mkH fF)) :=
      fun V => by
        let l : KGRing G X →+ KGGroup ↥H X :=
          { toFun := fun r => khConvActHom G X H (KGRing.classOf V * r) (mkH fF)
            map_zero' := by simp
            map_add' := fun a b => by simp [mul_add] }
        let r : KGRing G X →+ KGGroup ↥H X :=
          (khConvActHom G X H (KGRing.classOf V)).comp
            { toFun := fun r => khConvActHom G X H r (mkH fF)
              map_zero' := by simp
              map_add' := fun a b => by simp }
        have he₂ : l.comp mkG = r.comp mkG :=
          freeAbGrp_ext fun q => Quotient.inductionOn q fun W => hstep1 V W
        exact DFunLike.congr_fun he₂ f₂
    let l' : KGRing G X →+ KGGroup ↥H X :=
      { toFun := fun r => khConvActHom G X H (r * mkG f₂) (mkH fF)
        map_zero' := by simp
        map_add' := fun a b => by simp [add_mul] }
    let r' : KGRing G X →+ KGGroup ↥H X :=
      { toFun := fun r => khConvActHom G X H r (khConvActHom G X H (mkG f₂) (mkH fF))
        map_zero' := by simp
        map_add' := fun a b => by simp }
    have he₁ : l'.comp mkG = r'.comp mkG :=
      freeAbGrp_ext fun q => Quotient.inductionOn q fun V => hstep2 V
    exact DFunLike.congr_fun he₁ f₁

/-- Complexified convolution action `KGAlgebra G X →ₐ[ℂ] End_ℂ(ℂ ⊗_ℤ K_H(X))`. -/
private noncomputable def khModuleAlgHom (G X : Type) [Group G] [Fintype G] [Fintype X]
    [MulAction G X] (H : Subgroup G) :
    KGAlgebra G X →ₐ[ℂ] Module.End ℂ (TensorProduct ℤ ℂ (KGGroup ↥H X)) := by
  let liftEnd : (KGGroup ↥H X →+ KGGroup ↥H X) → Module.End ℂ (TensorProduct ℤ ℂ (KGGroup ↥H X)) :=
    fun φ =>
      let φL : KGGroup ↥H X →ₗ[ℤ] KGGroup ↥H X := φ.toIntLinearMap
      let mZ : TensorProduct ℤ ℂ (KGGroup ↥H X) →ₗ[ℤ] TensorProduct ℤ ℂ (KGGroup ↥H X) :=
        TensorProduct.map LinearMap.id φL
      { toFun := mZ
        map_add' := mZ.map_add
        map_smul' := fun c t =>
          TensorProduct.inductionOn t (fun _ _ => rfl)
            (fun x y hx hy => by rw [smul_add, map_add, hx, hy, map_add, smul_add]) }
  have hlaw := khConvAct_one_and_mul (G := G) (X := X) H
  let rHom : KGRing G X →+* Module.End ℂ (TensorProduct ℤ ℂ (KGGroup ↥H X)) :=
    { toFun := fun r => liftEnd (khConvActHom G X H r)
      map_one' := LinearMap.ext fun t =>
        TensorProduct.inductionOn t
          (fun c u => congrArg (c ⊗ₜ[ℤ] ·) (hlaw.1 u))
          (fun x y hx hy => by simp only [map_add, hx, hy])
      map_mul' := fun r₁ r₂ => LinearMap.ext fun t =>
        TensorProduct.inductionOn t
          (fun c u => congrArg (c ⊗ₜ[ℤ] ·) (hlaw.2 r₁ r₂ u))
          (fun x y hx hy => by simp only [map_add, Module.End.mul_apply, hx, hy])
      map_zero' := LinearMap.ext fun t =>
        TensorProduct.inductionOn t
          (fun c u => by
            have h0 : khConvActHom G X H 0 u = 0 := by rw [map_zero]; rfl
            exact (congrArg (c ⊗ₜ[ℤ] ·) h0).trans (TensorProduct.tmul_zero _ c))
          (fun x y hx hy => by rw [map_add, hx, hy]; simp)
      map_add' := fun r₁ r₂ => LinearMap.ext fun t =>
        TensorProduct.inductionOn t
          (fun c u => by
            have ha : khConvActHom G X H (r₁ + r₂) u =
                khConvActHom G X H r₁ u + khConvActHom G X H r₂ u := by rw [map_add]; rfl
            exact (congrArg (c ⊗ₜ[ℤ] ·) ha).trans (TensorProduct.tmul_add c _ _))
          (fun x y hx hy => by
            change liftEnd (khConvActHom G X H (r₁ + r₂)) (x + y) =
              liftEnd (khConvActHom G X H r₁) (x + y) + liftEnd (khConvActHom G X H r₂) (x + y)
            have hx' : liftEnd (khConvActHom G X H (r₁ + r₂)) x =
                liftEnd (khConvActHom G X H r₁) x + liftEnd (khConvActHom G X H r₂) x := hx
            have hy' : liftEnd (khConvActHom G X H (r₁ + r₂)) y =
                liftEnd (khConvActHom G X H r₁) y + liftEnd (khConvActHom G X H r₂) y := hy
            rw [map_add, hx', hy', map_add, map_add]; abel) }
  exact kgAlgebraLift rHom

/-- Normalizer pushforward `EquivBundle.conjPush H g hg` preserves irreducibility. -/
private lemma conjPush_isIrreducible {G X : Type*} [Group G] [MulAction G X] (H : Subgroup G)
    (g : G) (hg : ∀ h ∈ H, g⁻¹ * h * g ∈ H) (hg' : ∀ h ∈ H, g * h * g⁻¹ ∈ H)
    {F : EquivBundle ↥H X} (hF : F.IsIrreducible) :
    (F.conjPush H g hg).IsIrreducible := by
  refine ⟨?_, fun U hU => ?_⟩
  · rcases hF.1 with ⟨x₀, hx₀⟩
    exact ⟨g • x₀, by
      change Nontrivial (F.fiber (g⁻¹ • (g • x₀)))
      rwa [inv_smul_smul]⟩
  · let U' : ∀ x : X, Submodule ℂ (F.fiber x) := fun x =>
      (U (g • x)).comap (depLinearCast F.fiber (inv_smul_smul g x).symm).toLinearMap
    have hU' : F.IsSubbundle U' := fun h x y hxy v hv => by
      let h₁ : ↥H := ⟨g * h.1 * g⁻¹, hg' h.1 h.2⟩
      have hconj : (⟨g⁻¹ * h₁.1 * g, hg h₁.1 h₁.2⟩ : ↥H) = h :=
        Subtype.ext (by dsimp [h₁]; group)
      have hxy₁ : h₁ • (g • x) = g • y := by
        have hxy' : h.1 • x = y := hxy
        change (g * h.1 * g⁻¹) • (g • x) = g • y
        rw [mul_smul, mul_smul, inv_smul_smul, hxy']
      have hmem := hU h₁ (g • x) (g • y) hxy₁
        (depLinearCast F.fiber (inv_smul_smul g x).symm v) hv
      change depLinearCast F.fiber (inv_smul_smul g y).symm (F.transport h x y hxy v) ∈ U (g • y)
      have heq : depLinearCast F.fiber (inv_smul_smul g y).symm (F.transport h x y hxy v) =
          (F.conjPush H g hg).transport h₁ (g • x) (g • y) hxy₁
            (depLinearCast F.fiber (inv_smul_smul g x).symm v) := by
        change depLinearCast F.fiber (inv_smul_smul g y).symm (F.transport h x y hxy v) =
          F.transport ⟨g⁻¹ * h₁.1 * g, hg h₁.1 h₁.2⟩ (g⁻¹ • (g • x)) (g⁻¹ • (g • y)) _
            (depLinearCast F.fiber (inv_smul_smul g x).symm v)
        have hstep : ∀ (h₀ : ↥H) (_ : h₀ = h) (x' : X) (hx' : x' = x) (y' : X) (hy' : y' = y)
            (hp : h₀ • x' = y'),
            depLinearCast F.fiber hy'.symm (F.transport h x y hxy v) =
              F.transport h₀ x' y' hp (depLinearCast F.fiber hx'.symm v) := by
          rintro _ rfl _ rfl _ rfl _; rfl
        exact hstep _ hconj _ (inv_smul_smul g x) _ (inv_smul_smul g y) _
      rw [heq]; exact hmem
    rcases hF.2 U' hU' with hbot | htop
    · have hcancel : ∀ {a b : X} (p : a = b) (t : F.fiber a),
          depLinearCast F.fiber p.symm (depLinearCast F.fiber p t) = t := by
        rintro _ _ rfl _; rfl
      have hU_smul : ∀ (y : X) (w : F.fiber (g⁻¹ • (g • y))),
          w ∈ U (g • y) → w = 0 := fun y w hw => by
        have hmem : depLinearCast F.fiber (inv_smul_smul g y) w ∈ U' y := by
          change depLinearCast F.fiber (inv_smul_smul g y).symm
            (depLinearCast F.fiber (inv_smul_smul g y) w) ∈ U (g • y)
          rwa [hcancel]
        rw [hbot y] at hmem
        exact (depLinearCast F.fiber (inv_smul_smul g y)).injective
          (hmem.trans (map_zero _).symm)
      refine Or.inl fun x => (Submodule.eq_bot_iff _).mpr ?_
      have hgoal : ∀ (z : X) (_ : g • (g⁻¹ • x) = z) (v : F.fiber (g⁻¹ • z)),
          v ∈ U z → v = 0 := by
        rintro _ rfl v hv; exact hU_smul (g⁻¹ • x) v hv
      exact hgoal x (smul_inv_smul g x)
    · have hcancel : ∀ {a b : X} (p : a = b) (t : F.fiber a),
          depLinearCast F.fiber p.symm (depLinearCast F.fiber p t) = t := by
        rintro _ _ rfl _; rfl
      have hU_smul : ∀ (y : X) (w : F.fiber (g⁻¹ • (g • y))), w ∈ U (g • y) := fun y w => by
        have hmem : depLinearCast F.fiber (inv_smul_smul g y) w ∈ U' y := by
          rw [htop y]; trivial
        change depLinearCast F.fiber (inv_smul_smul g y).symm
          (depLinearCast F.fiber (inv_smul_smul g y) w) ∈ U (g • y) at hmem
        rwa [hcancel] at hmem
      refine Or.inr fun x => Submodule.eq_top_iff'.mpr ?_
      have hgoal : ∀ (z : X) (_ : g • (g⁻¹ • x) = z) (v : F.fiber (g⁻¹ • z)),
          v ∈ U z := by rintro _ rfl v; exact hU_smul (g⁻¹ • x) v
      exact hgoal x (smul_inv_smul g x)

/-- For any normal pair `H ⊴ H' ≤ G`, `H'` acts by permutations on the canonical basis
`B_H(X) = IrredBundleClass ↥H X` of irreducible `H`-equivariant vector bundles on `X` (descending
to `H'/H`). -/
private lemma hprimeConj_mem {G : Type*} [Group G] {H H' : Subgroup G}
    (hpair : IsNormalPair H H') (k : ↥H') (h : G) (hh : h ∈ H) :
    k.1⁻¹ * h * k.1 ∈ H := by
  simpa only [inv_inv] using hpair.2 h hh k.1⁻¹ (H'.inv_mem k.2)

private noncomputable def hprimePermSmul {G X : Type*} [Group G] [MulAction G X]
    {H H' : Subgroup G} (hpair : IsNormalPair H H') (k : ↥H')
    (b : IrredBundleClass ↥H X) : IrredBundleClass ↥H X :=
  Quotient.liftOn b
    (fun B => Quotient.mk (irredBundleSetoid ↥H X)
      ⟨B.1.conjPush H k.1 (hprimeConj_mem hpair k),
        conjPush_isIrreducible H k.1 (hprimeConj_mem hpair k)
          (fun h hh => hpair.2 h hh k.1 k.2) B.2⟩)
    fun _ _ ⟨e⟩ => Quotient.sound
      ⟨{ app := fun x => e.app (k.1⁻¹ • x)
         comm := fun h _ _ _ v =>
           e.comm ⟨k.1⁻¹ * h.1 * k.1, hprimeConj_mem hpair k h.1 h.2⟩ _ _ _ v }⟩

private lemma hprimePermSmul_one {G X : Type*} [Group G] [MulAction G X]
    {H H' : Subgroup G} (hpair : IsNormalPair H H') (b : IrredBundleClass ↥H X) :
    hprimePermSmul hpair 1 b = b :=
  Quotient.inductionOn b fun B => Quotient.sound
    ⟨{ app := fun x => depLinearCast B.1.fiber
         ((congrArg (· • x) inv_one).trans (one_smul G x))
       comm := fun h x y hxy v => by
         have h1 : (⟨(1 : G)⁻¹ * h.1 * 1, hprimeConj_mem hpair 1 h.1 h.2⟩ : ↥H) = h :=
           Subtype.ext (by group)
         have hstep : ∀ (h₀ : ↥H) (_ : h₀ = h) (x' : X) (hx' : x' = x) (y' : X) (hy' : y' = y)
             (hp : h₀ • x' = y') (w : B.1.fiber x'),
             depLinearCast B.1.fiber hy' (B.1.transport h₀ x' y' hp w) =
               B.1.transport h x y hxy (depLinearCast B.1.fiber hx' w) := by
           rintro _ rfl _ rfl _ rfl _ _; rfl
         exact hstep _ h1 _ ((congrArg (· • x) inv_one).trans (one_smul G x)) _
           ((congrArg (· • y) inv_one).trans (one_smul G y)) _ v }⟩

private lemma hprimePermSmul_mul {G X : Type*} [Group G] [MulAction G X]
    {H H' : Subgroup G} (hpair : IsNormalPair H H') (k₁ k₂ : ↥H')
    (b : IrredBundleClass ↥H X) :
    hprimePermSmul hpair (k₁ * k₂) b = hprimePermSmul hpair k₁ (hprimePermSmul hpair k₂ b) :=
  Quotient.inductionOn b fun B => Quotient.sound
    ⟨{ app := fun x => depLinearCast B.1.fiber
         ((congrArg (· • x) (mul_inv_rev k₁.1 k₂.1)).trans (mul_smul k₂.1⁻¹ k₁.1⁻¹ x))
       comm := fun h x y hxy v => by
         have hm :
             (⟨(k₁ * k₂).1⁻¹ * h.1 * (k₁ * k₂).1,
               hprimeConj_mem hpair (k₁ * k₂) h.1 h.2⟩ : ↥H) =
             ⟨k₂.1⁻¹ * (k₁.1⁻¹ * h.1 * k₁.1) * k₂.1,
               hprimeConj_mem hpair k₂ _ (hprimeConj_mem hpair k₁ h.1 h.2)⟩ :=
           Subtype.ext (by change (k₁.1 * k₂.1)⁻¹ * h.1 * (k₁.1 * k₂.1) = _; group)
         have hstep : ∀ (h₀ h₁ : ↥H) (_ : h₀ = h₁) (x₀ x₁ : X) (hx : x₀ = x₁)
             (y₀ y₁ : X) (hy : y₀ = y₁) (hp₀ : h₀ • x₀ = y₀) (hp₁ : h₁ • x₁ = y₁)
             (w : B.1.fiber x₀),
             depLinearCast B.1.fiber hy (B.1.transport h₀ x₀ y₀ hp₀ w) =
               B.1.transport h₁ x₁ y₁ hp₁ (depLinearCast B.1.fiber hx w) := by
           rintro _ _ rfl _ _ rfl _ _ rfl _ _ _; rfl
         exact hstep _ _ hm _ _
           ((congrArg (· • x) (mul_inv_rev k₁.1 k₂.1)).trans (mul_smul k₂.1⁻¹ k₁.1⁻¹ x)) _ _
           ((congrArg (· • y) (mul_inv_rev k₁.1 k₂.1)).trans (mul_smul k₂.1⁻¹ k₁.1⁻¹ y)) _ _ v }⟩

/-- Crucial equivariance intertwining lemma: because `V` is `G`-equivariant on `X × X` (not merely
`H`-equivariant), normalizer pushforward by any `g ∈ G` normalizing `H` commutes with left
convolution `V ⋆ -` up to canonical `H`-equivariant bundle isomorphism:
`g_*(V ⋆ F) ≅ V ⋆ (g_* F)`. -/
private noncomputable def conjPushConvActEquiv {G : Type*} {X : Type} [Group G] [Fintype X]
    [MulAction G X] (H : Subgroup G) (g : G) (hg : ∀ h ∈ H, g⁻¹ * h * g ∈ H)
    (V : EquivBundle G (X × X)) (F : EquivBundle ↥H X) :
    EquivBundleEquiv ((V.convAct H F).conjPush H g hg)
      (V.convAct H (F.conjPush H g hg)) where
  app x :=
    let fwd : ∀ w : X, V.fiber (g⁻¹ • x, g⁻¹ • w) ⊗[ℂ] F.fiber (g⁻¹ • w) →ₗ[ℂ]
        V.fiber (x, w) ⊗[ℂ] F.fiber (g⁻¹ • w) := fun w =>
      TensorProduct.map
        (V.transport g (g⁻¹ • x, g⁻¹ • w) (x, w)
          (Prod.ext (smul_inv_smul g x) (smul_inv_smul g w))) LinearMap.id
    let bwd : ∀ y : X, V.fiber (x, g • y) ⊗[ℂ] F.fiber (g⁻¹ • (g • y)) →ₗ[ℂ]
        V.fiber (g⁻¹ • x, y) ⊗[ℂ] F.fiber y := fun y =>
      TensorProduct.map
        (V.transport g⁻¹ (x, g • y) (g⁻¹ • x, y) (Prod.ext rfl (inv_smul_smul g y)))
        (depLinearCast F.fiber (inv_smul_smul g y)).toLinearMap
    have hV_lg : ∀ (p q : X × X) (hpq : g • p = q) (hqp : g⁻¹ • q = p) (v : V.fiber p),
        V.transport g⁻¹ q p hqp (V.transport g p q hpq v) = v := fun p q hpq hqp v => by
      have hc : V.transport g⁻¹ q p hqp (V.transport g p q hpq v) =
          V.transport (g⁻¹ * g) p p (by rw [mul_smul, hpq, hqp]) v :=
        LinearMap.congr_fun (V.transport_mul g⁻¹ g p q p hpq hqp) v
      have h1 : ∀ hp : (g⁻¹ * g) • p = p, V.transport (g⁻¹ * g) p p hp v = v := by
        rw [inv_mul_cancel g]; intro _; exact LinearMap.congr_fun (V.transport_one p) v
      exact hc.trans (h1 _)
    have hV_rg : ∀ (p q : X × X) (hqp : g⁻¹ • q = p) (hpq : g • p = q) (v : V.fiber q),
        V.transport g p q hpq (V.transport g⁻¹ q p hqp v) = v := fun p q hqp hpq v => by
      have hc : V.transport g p q hpq (V.transport g⁻¹ q p hqp v) =
          V.transport (g * g⁻¹) q q (by rw [mul_smul, hqp, hpq]) v :=
        LinearMap.congr_fun (V.transport_mul g g⁻¹ q p q hqp hpq) v
      have h1 : ∀ hq : (g * g⁻¹) • q = q, V.transport (g * g⁻¹) q q hq v = v := by
        rw [mul_inv_cancel g]; intro _; exact LinearMap.congr_fun (V.transport_one q) v
      exact hc.trans (h1 _)
    { toFun := fun f w => fwd w (f (g⁻¹ • w))
      invFun := fun f y => bwd y (f (g • y))
      left_inv := fun f => funext fun y => by
        have hst : ∀ (u : X) (hu : u = y) (hp : g • (g⁻¹ • x, u) = (x, g • y))
            (fu : V.fiber (g⁻¹ • x, u) ⊗[ℂ] F.fiber u),
            (TensorProduct.map
              (V.transport g⁻¹ (x, g • y) (g⁻¹ • x, y) (Prod.ext rfl (inv_smul_smul g y)))
              (depLinearCast F.fiber hu).toLinearMap).comp
              (TensorProduct.map (V.transport g (g⁻¹ • x, u) (x, g • y) hp) LinearMap.id) fu =
            TensorProduct.map (depLinearCast (fun t => V.fiber (g⁻¹ • x, t)) hu).toLinearMap
              (depLinearCast F.fiber hu).toLinearMap fu := by
          rintro _ rfl hp fu
          refine LinearMap.congr_fun (TensorProduct.ext' fun v s => ?_) fu
          exact congrArg (· ⊗ₜ[ℂ] s) (hV_lg _ _ _ _ v)
        have hfc : ∀ (u : X) (hu : u = y),
            TensorProduct.map (depLinearCast (fun t => V.fiber (g⁻¹ • x, t)) hu).toLinearMap
              (depLinearCast F.fiber hu).toLinearMap (f u) = f y := by
          rintro _ rfl; exact LinearMap.congr_fun TensorProduct.map_id (f _)
        exact (hst (g⁻¹ • (g • y)) (inv_smul_smul g y) _ (f (g⁻¹ • (g • y)))).trans
          (hfc (g⁻¹ • (g • y)) (inv_smul_smul g y))
      right_inv := fun f => funext fun w => by
        have hst : ∀ (z : X) (hz : z = w) (fz : V.fiber (x, z) ⊗[ℂ] F.fiber (g⁻¹ • z)),
            (fwd w).comp (TensorProduct.map
              (V.transport g⁻¹ (x, z) (g⁻¹ • x, g⁻¹ • w) (Prod.ext rfl (congrArg (g⁻¹ • ·) hz)))
              (depLinearCast F.fiber (congrArg (g⁻¹ • ·) hz)).toLinearMap) fz =
            TensorProduct.map (depLinearCast (fun t => V.fiber (x, t)) hz).toLinearMap
              (depLinearCast F.fiber (congrArg (g⁻¹ • ·) hz)).toLinearMap fz := by
          rintro _ rfl fz
          refine LinearMap.congr_fun (TensorProduct.ext' fun v s => ?_) fz
          exact congrArg (· ⊗ₜ[ℂ] s) (hV_rg _ _ _ _ v)
        have hfc : ∀ (z : X) (hz : z = w),
            TensorProduct.map (depLinearCast (fun t => V.fiber (x, t)) hz).toLinearMap
              (depLinearCast F.fiber (congrArg (g⁻¹ • ·) hz)).toLinearMap (f z) = f w := by
          rintro _ rfl; exact LinearMap.congr_fun TensorProduct.map_id (f _)
        exact (hst (g • (g⁻¹ • w)) (smul_inv_smul g w) (f (g • (g⁻¹ • w)))).trans
          (hfc (g • (g⁻¹ • w)) (smul_inv_smul g w))
      map_add' := fun f₁ f₂ => funext fun w => map_add (fwd w) (f₁ (g⁻¹ • w)) (f₂ (g⁻¹ • w))
      map_smul' := fun c f => funext fun w => map_smul (fwd w) c (f (g⁻¹ • w)) }
  comm h x x' hx f := funext fun w => by
    let h' : ↥H := ⟨g⁻¹ * h.1 * g, hg h.1 h.2⟩
    have hu : h'⁻¹ • (g⁻¹ • w) = g⁻¹ • (h⁻¹ • w) := by
      change (g⁻¹ * h.1 * g)⁻¹ • (g⁻¹ • w) = g⁻¹ • (h.1⁻¹ • w)
      rw [← mul_smul, ← mul_smul]; congr 1; group
    have hst : ∀ (y : X) (_ : y = g⁻¹ • (h⁻¹ • w)) (hp1 : h'.1 • y = g⁻¹ • w)
        (hp2 : h' • y = g⁻¹ • w) (fy : V.fiber (g⁻¹ • x, y) ⊗[ℂ] F.fiber y),
        (TensorProduct.map
          (V.transport g (g⁻¹ • x', g⁻¹ • w) (x', w)
            (Prod.ext (smul_inv_smul g x') (smul_inv_smul g w)))
          (LinearMap.id : F.fiber (g⁻¹ • w) →ₗ[ℂ] F.fiber (g⁻¹ • w))).comp
          (TensorProduct.map
            (V.transport h'.1 (g⁻¹ • x, y) (g⁻¹ • x', g⁻¹ • w)
              (Prod.ext (by
                change (g⁻¹ * h.1 * g) • (g⁻¹ • x) = g⁻¹ • x'
                rw [mul_smul, mul_smul, smul_inv_smul]; exact congrArg (g⁻¹ • ·) hx) hp1))
            (F.transport h' y (g⁻¹ • w) hp2)) fy =
        (TensorProduct.map
          (V.transport h.1 (x, h⁻¹ • w) (x', w) (Prod.ext hx (smul_inv_smul h.1 w)))
          (F.transport h' y (g⁻¹ • w) hp2)).comp
          (TensorProduct.map
            (V.transport g (g⁻¹ • x, y) (x, h⁻¹ • w)
              (Prod.ext (smul_inv_smul g x) (by
                have hg1 : g • (h'.1 • y) = w := by rw [hp1, smul_inv_smul]
                have hg2 : h.1⁻¹ * (g * h'.1) = g := by
                  change h.1⁻¹ * (g * (g⁻¹ * h.1 * g)) = g; group
                change g • y = h.1⁻¹ • w
                rw [← hg2, mul_smul, mul_smul, hg1])))
            (LinearMap.id : F.fiber y →ₗ[ℂ] F.fiber y)) fy := by
      intro y hy; cases hy; intro hp1 hp2 fy
      refine LinearMap.congr_fun (TensorProduct.ext' fun v s => ?_) fy
      refine congrArg (· ⊗ₜ[ℂ] F.transport h' _ _ hp2 s) ?_
      have hpA : h'.1 • (g⁻¹ • x, g⁻¹ • (h⁻¹ • w)) = (g⁻¹ • x', g⁻¹ • w) := Prod.ext
        (by change (g⁻¹ * h.1 * g) • (g⁻¹ • x) = g⁻¹ • x'
            rw [mul_smul, mul_smul, smul_inv_smul]; exact congrArg (g⁻¹ • ·) hx) hp1
      have hpB : g • (g⁻¹ • x, g⁻¹ • (h⁻¹ • w)) = (x, h⁻¹ • w) :=
        Prod.ext (smul_inv_smul g x) (smul_inv_smul g (h.1⁻¹ • w))
      have h1 := LinearMap.congr_fun (V.transport_mul g h'.1
        (g⁻¹ • x, g⁻¹ • (h⁻¹ • w)) (g⁻¹ • x', g⁻¹ • w) (x', w) hpA
        (Prod.ext (smul_inv_smul g x') (smul_inv_smul g w))) v
      have h2 := LinearMap.congr_fun (V.transport_mul h.1 g
        (g⁻¹ • x, g⁻¹ • (h⁻¹ • w)) (x, h⁻¹ • w) (x', w) hpB
        (Prod.ext hx (smul_inv_smul h.1 w))) v
      have he : g * h'.1 = h.1 * g := by change g * (g⁻¹ * h.1 * g) = h.1 * g; group
      have hm : ∀ (a b : G) (hab : a = b)
          (pa : a • (g⁻¹ • x, g⁻¹ • (h⁻¹ • w)) = (x', w))
          (pb : b • (g⁻¹ • x, g⁻¹ • (h⁻¹ • w)) = (x', w)),
          V.transport a _ _ pa v = V.transport b _ _ pb v := by
        intro a b hab; cases hab; intro _ _; rfl
      exact h1.trans ((hm _ _ he _ _).trans h2.symm)
    have hRHS : ∀ (y : X) (hy : y = g⁻¹ • (h⁻¹ • w)) (hp1 : h'.1 • y = g⁻¹ • w)
        (hp2 : h' • y = g⁻¹ • w),
        (TensorProduct.map (V.transport g (g⁻¹ • x', g⁻¹ • w) (x', w)
            (Prod.ext (smul_inv_smul g x') (smul_inv_smul g w))) LinearMap.id)
          ((TensorProduct.map (V.transport h'.1 (g⁻¹ • x, y) (g⁻¹ • x', g⁻¹ • w)
              (Prod.ext (by change (g⁻¹ * h.1 * g) • (g⁻¹ • x) = g⁻¹ • x'
                            rw [mul_smul, mul_smul, smul_inv_smul]
                            exact congrArg (g⁻¹ • ·) hx) hp1))
            (F.transport h' y (g⁻¹ • w) hp2)) (f y)) =
        (TensorProduct.map (V.transport h.1 (x, h⁻¹ • w) (x', w)
            (Prod.ext hx (smul_inv_smul h.1 w)))
          (F.transport h' (g⁻¹ • (h⁻¹ • w)) (g⁻¹ • w)
            (by rw [← hu]; exact smul_inv_smul h' (g⁻¹ • w))))
          ((TensorProduct.map (V.transport g (g⁻¹ • x, g⁻¹ • (h⁻¹ • w)) (x, h⁻¹ • w)
              (Prod.ext (smul_inv_smul g x) (smul_inv_smul g (h⁻¹ • w)))) LinearMap.id)
            (f (g⁻¹ • (h⁻¹ • w)))) := by
      intro y hy; cases hy; intro hp1 hp2
      exact hst _ rfl hp1 hp2 (f _)
    exact hRHS (h'⁻¹ • (g⁻¹ • w)) hu (smul_inv_smul h'.1 (g⁻¹ • w))
      (smul_inv_smul h' (g⁻¹ • w))

/-- Second orthogonality relation for irreducible equivariant vector bundles over any finite group
`K` on a finite `K`-set `X`:
`∑_{b ∈ B_K(X)} tr(a₁ | b_{y₁}) * tr(a₂⁻¹ | b_{y₂}) = #{h ∈ K | h • y₁ = y₂ ∧ h a₁ h⁻¹ = a₂}`
whenever `a₁ • y₁ = y₁` and `a₂ • y₂ = y₂`. -/
lemma sum_irredBundle_fiberTrace {K X : Type} [Group K] [Fintype K] [Finite X]
    [MulAction K X] [DecidableEq X] (a₁ a₂ : K) (y₁ y₂ : X) :
    let _ := Classical.decEq K
    ∑ b : IrredBundleClass K X, b.rep.fiberTrace a₁ y₁ * b.rep.fiberTrace a₂⁻¹ y₂ =
      if a₁ • y₁ = y₁ ∧ a₂ • y₂ = y₂ then
        ((Finset.univ.filter fun h : K => h • y₁ = y₂ ∧ h * a₁ * h⁻¹ = a₂).card : ℂ)
      else 0 := by
  classical
  cases nonempty_fintype X
  intro
  by_cases hfix : a₁ • y₁ = y₁ ∧ a₂ • y₂ = y₂
  · rw [if_pos hfix]
    have hbij := orbitIrredToBundle_bijective (G := K) (X := X)
    let eB := Equiv.ofBijective (orbitIrredToBundle (G := K) (X := X)) hbij
    rw [← Equiv.sum_comp eB]
    refine (Fintype.sum_sigma (f := fun q :
      Σ ω : MulAction.orbitRel.Quotient K X, IrredRep ↥(MulAction.stabilizer K ω.out) =>
        (eB q).rep.fiberTrace a₁ y₁ * (eB q).rep.fiberTrace a₂⁻¹ y₂)).trans ?_
    have hrep_tr : ∀ (ω : MulAction.orbitRel.Quotient K X)
        (ρ : IrredRep ↥(MulAction.stabilizer K ω.out)) (a : K) (y : X),
        (eB ⟨ω, ρ⟩).rep.fiberTrace a y = (indBundle ω.out ρ.rep).fiberTrace a y := by
      intro ω ρ a y
      have hmk : eB ⟨ω, ρ⟩ = Quotient.mk (irredBundleSetoid K X)
          ⟨indBundle ω.out ρ.rep, indBundle_isIrreducible ω.out (Quotient.out ρ).2⟩ := rfl
      rcases Quotient.exact ((Quotient.out_eq (eB ⟨ω, ρ⟩)).trans hmk) with ⟨e⟩
      exact fiberTrace_equiv e a y
    let ω₁ : MulAction.orbitRel.Quotient K X := Quotient.mk (MulAction.orbitRel K X) y₁
    have hω_sum : ∀ ω : MulAction.orbitRel.Quotient K X,
        (∑ ρ : IrredRep ↥(MulAction.stabilizer K ω.out),
          (eB ⟨ω, ρ⟩).rep.fiberTrace a₁ y₁ * (eB ⟨ω, ρ⟩).rep.fiberTrace a₂⁻¹ y₂) =
        if ω = ω₁ then
          ((Finset.univ.filter fun h : K => h • y₁ = y₂ ∧ h * a₁ * h⁻¹ = a₂).card : ℂ)
        else 0 := fun ω => by
      simp_rw [hrep_tr, indBundle_fiberTrace]
      by_cases hω : ω = ω₁
      · rw [if_pos hω]
        let S := MulAction.stabilizer K ω.out
        have hS0 : (Fintype.card ↥S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        have hinv : ∀ (u₂ : K) (hu₂ : u₂ • ω.out = y₂),
            u₂⁻¹ * a₂⁻¹ * u₂ ∈ S ∧ u₂⁻¹ * a₂ * u₂ ∈ S := fun u₂ hu₂ => by
          have hm : u₂⁻¹ * a₂ * u₂ ∈ S := by
            change (u₂⁻¹ * a₂ * u₂) • ω.out = ω.out
            rw [mul_smul, mul_smul, hu₂, hfix.2, inv_smul_eq_iff, hu₂]
          have hmi : u₂⁻¹ * a₂⁻¹ * u₂ = (u₂⁻¹ * a₂ * u₂)⁻¹ := by group
          exact ⟨hmi ▸ S.inv_mem hm, hm⟩
        have hpull : (∑ ρ : IrredRep ↥S,
            ((Fintype.card ↥S : ℂ)⁻¹ *
              ∑ u₁ : K, if h₁ : u₁ • ω.out = y₁ ∧ u₁⁻¹ * a₁ * u₁ ∈ S then
                ρ.rep.character ⟨u₁⁻¹ * a₁ * u₁, h₁.2⟩ else 0) *
            ((Fintype.card ↥S : ℂ)⁻¹ *
              ∑ u₂ : K, if h₂ : u₂ • ω.out = y₂ ∧ u₂⁻¹ * a₂⁻¹ * u₂ ∈ S then
                ρ.rep.character ⟨u₂⁻¹ * a₂⁻¹ * u₂, h₂.2⟩ else 0)) =
            (Fintype.card ↥S : ℂ)⁻¹ * (Fintype.card ↥S : ℂ)⁻¹ *
              ∑ u₁ ∈ Finset.univ.filter (fun u : K => u • ω.out = y₁),
                ∑ u₂ ∈ Finset.univ.filter (fun u : K => u • ω.out = y₂),
                  ((Finset.univ.filter fun s : ↥S =>
                    s.1 * (u₁⁻¹ * a₁ * u₁) * s.1⁻¹ = u₂⁻¹ * a₂ * u₂).card : ℂ) := by
          let U₁ := Finset.univ.filter fun u : K => u • ω.out = y₁
          let U₂ := Finset.univ.filter fun u : K => u • ω.out = y₂
          have hm1 : ∀ u : ↥U₁, u.1⁻¹ * a₁ * u.1 ∈ S := fun u => by
            have hu := (Finset.mem_filter.mp u.2).2
            change (u.1⁻¹ * a₁ * u.1) • ω.out = ω.out
            rw [mul_smul, mul_smul, hu, hfix.1, inv_smul_eq_iff, hu]
          have hm2 : ∀ u : ↥U₂, u.1⁻¹ * a₂ * u.1 ∈ S := fun u =>
            (hinv u.1 (Finset.mem_filter.mp u.2).2).2
          have hs1 : ∀ ρ : IrredRep ↥S,
              (∑ u₁ : K, if h₁ : u₁ • ω.out = y₁ ∧ u₁⁻¹ * a₁ * u₁ ∈ S then
                ρ.rep.character ⟨u₁⁻¹ * a₁ * u₁, h₁.2⟩ else 0) =
              ∑ u₁ ∈ U₁.attach, ρ.character ⟨u₁.1⁻¹ * a₁ * u₁.1, hm1 u₁⟩ := fun ρ => by
            let f₁ : K → ℂ := fun u =>
              if h₁ : u • ω.out = y₁ ∧ u⁻¹ * a₁ * u ∈ S then
                ρ.rep.character ⟨u⁻¹ * a₁ * u, h₁.2⟩ else 0
            have hf1 : (∑ u : K, f₁ u) = ∑ u ∈ U₁, f₁ u := by
              rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun u _ => by
                by_cases hu : u • ω.out = y₁
                · rw [if_pos hu]
                · rw [if_neg hu]; exact dif_neg fun h => hu h.1
            rw [hf1, ← U₁.sum_attach]
            refine Finset.sum_congr rfl fun u _ => ?_
            dsimp only [f₁]; rw [dif_pos ⟨(Finset.mem_filter.mp u.2).2, hm1 u⟩]
            exact congrArg (fun q : IrredRep ↥S => q.character _) (Quotient.out_eq ρ)
          have hs2 : ∀ ρ : IrredRep ↥S,
              (∑ u₂ : K, if h₂ : u₂ • ω.out = y₂ ∧ u₂⁻¹ * a₂⁻¹ * u₂ ∈ S then
                ρ.rep.character ⟨u₂⁻¹ * a₂⁻¹ * u₂, h₂.2⟩ else 0) =
              ∑ u₂ ∈ U₂.attach,
                ρ.character (⟨u₂.1⁻¹ * a₂ * u₂.1, hm2 u₂⟩ : ↥S)⁻¹ := fun ρ => by
            let f₂ : K → ℂ := fun u =>
              if h₂ : u • ω.out = y₂ ∧ u⁻¹ * a₂⁻¹ * u ∈ S then
                ρ.rep.character ⟨u⁻¹ * a₂⁻¹ * u, h₂.2⟩ else 0
            have hf2 : (∑ u : K, f₂ u) = ∑ u ∈ U₂, f₂ u := by
              rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun u _ => by
                by_cases hu : u • ω.out = y₂
                · rw [if_pos hu]
                · rw [if_neg hu]; exact dif_neg fun h => hu h.1
            rw [hf2, ← U₂.sum_attach]
            refine Finset.sum_congr rfl fun u _ => ?_
            rcases hinv u.1 (Finset.mem_filter.mp u.2).2 with ⟨hmi, hm⟩
            dsimp only [f₂]; rw [dif_pos ⟨(Finset.mem_filter.mp u.2).2, hmi⟩]
            have heq : (⟨u.1⁻¹ * a₂⁻¹ * u.1, hmi⟩ : ↥S) = (⟨u.1⁻¹ * a₂ * u.1, hm⟩ : ↥S)⁻¹ :=
              Subtype.ext (by change u.1⁻¹ * a₂⁻¹ * u.1 = (u.1⁻¹ * a₂ * u.1)⁻¹; group)
            rw [heq]; exact congrArg (fun q : IrredRep ↥S => q.character _) (Quotient.out_eq ρ)
          simp_rw [hs1, hs2]
          have hpc : ∀ ρ : IrredRep ↥S,
              ((Fintype.card ↥S : ℂ)⁻¹ *
                ∑ u₁ ∈ U₁.attach, ρ.character ⟨u₁.1⁻¹ * a₁ * u₁.1, hm1 u₁⟩) *
              ((Fintype.card ↥S : ℂ)⁻¹ *
                ∑ u₂ ∈ U₂.attach, ρ.character (⟨u₂.1⁻¹ * a₂ * u₂.1, hm2 u₂⟩ : ↥S)⁻¹) =
              (Fintype.card ↥S : ℂ)⁻¹ * (Fintype.card ↥S : ℂ)⁻¹ *
                ∑ u₁ ∈ U₁.attach, ∑ u₂ ∈ U₂.attach,
                  ρ.character ⟨u₁.1⁻¹ * a₁ * u₁.1, hm1 u₁⟩ *
                    ρ.character (⟨u₂.1⁻¹ * a₂ * u₂.1, hm2 u₂⟩ : ↥S)⁻¹ := fun ρ => by
            have hdist : (∑ u₁ ∈ U₁.attach, ρ.character ⟨u₁.1⁻¹ * a₁ * u₁.1, hm1 u₁⟩) *
                (∑ u₂ ∈ U₂.attach, ρ.character (⟨u₂.1⁻¹ * a₂ * u₂.1, hm2 u₂⟩ : ↥S)⁻¹) =
                ∑ u₁ ∈ U₁.attach, ∑ u₂ ∈ U₂.attach,
                  ρ.character ⟨u₁.1⁻¹ * a₁ * u₁.1, hm1 u₁⟩ *
                    ρ.character (⟨u₂.1⁻¹ * a₂ * u₂.1, hm2 u₂⟩ : ↥S)⁻¹ := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
            rw [← hdist]; ring
          simp_rw [hpc, ← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          conv_rhs => rw [← U₁.sum_attach]
          refine Finset.sum_congr rfl fun u₁ _ => ?_
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          conv_rhs => rw [← U₂.sum_attach]
          refine Finset.sum_congr rfl fun u₂ _ => ?_
          rw [irredRep_second_orthogonality (⟨u₁.1⁻¹ * a₁ * u₁.1, hm1 u₁⟩ : ↥S)
            ⟨u₂.1⁻¹ * a₂ * u₂.1, hm2 u₂⟩]
          congr 2
          exact Finset.filter_congr fun s _ =>
            ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
        rw [hpull]
        -- Count triples `(u₁, u₂, s)` vs `h = u₂ * s * u₁⁻¹`: fiber size is `|S|²`.
        have hrel₁ : MulAction.orbitRel K X y₁ ω.out :=
          Quotient.exact (hω.symm.trans (Quotient.out_eq ω).symm)
        rcases hrel₁ with ⟨g₁, hg₁⟩
        have hg₁' : g₁ • ω.out = y₁ := hg₁
        let F₁ := Finset.univ.filter fun u : K => u • ω.out = y₁
        let F₂ := Finset.univ.filter fun u : K => u • ω.out = y₂
        let Hgood := Finset.univ.filter fun h : K => h • y₁ = y₂ ∧ h * a₁ * h⁻¹ = a₂
        have hcardF₁ : F₁.card = Fintype.card ↥S := by
          rw [← Finset.card_univ]
          refine Finset.card_bij (fun u hu => ⟨g₁⁻¹ * u, by
              change (g₁⁻¹ * u) • ω.out = ω.out
              rw [mul_smul, (Finset.mem_filter.mp hu).2, inv_smul_eq_iff, hg₁']⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => mul_left_cancel (congrArg Subtype.val h))
            (fun s _ => ⟨g₁ * s.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have hs : s.1 • ω.out = ω.out := s.2
              rw [mul_smul, hs, hg₁']⟩,
              Subtype.ext (inv_mul_cancel_left g₁ s.1)⟩)
        have hinner_const : ∀ u₁ ∈ F₁,
            (∑ u₂ ∈ F₂, ((Finset.univ.filter fun s : ↥S =>
              s.1 * (u₁⁻¹ * a₁ * u₁) * s.1⁻¹ = u₂⁻¹ * a₂ * u₂).card : ℂ)) =
            (Fintype.card ↥S : ℂ) * (Hgood.card : ℂ) := fun u₁ hu₁ => by
          have hu₁' : u₁ • ω.out = y₁ := (Finset.mem_filter.mp hu₁).2
          norm_cast
          let pairs := (F₂ ×ˢ (Finset.univ : Finset ↥S)).filter fun p : K × ↥S =>
            p.2.1 * (u₁⁻¹ * a₁ * u₁) * p.2.1⁻¹ = p.1⁻¹ * a₂ * p.1
          have hp1 : (∑ u₂ ∈ F₂, (Finset.univ.filter fun s : ↥S =>
              s.1 * (u₁⁻¹ * a₁ * u₁) * s.1⁻¹ = u₂⁻¹ * a₂ * u₂).card) = pairs.card := by
            rw [Finset.card_filter, Finset.sum_product]
            exact Finset.sum_congr rfl fun u₂ _ => Finset.card_filter _ _
          change (∑ u₂ ∈ F₂, (Finset.univ.filter fun s : ↥S =>
              s.1 * (u₁⁻¹ * a₁ * u₁) * s.1⁻¹ = u₂⁻¹ * a₂ * u₂).card) =
            Fintype.card ↥S * Hgood.card
          rw [hp1]
          have hfib : pairs.card =
              ∑ h ∈ Hgood, (pairs.filter fun p : K × ↥S => p.1 * p.2.1 * u₁⁻¹ = h).card :=
            Finset.card_eq_sum_card_fiberwise fun p hp => by
              rcases Finset.mem_filter.mp hp with ⟨hprod, heq⟩
              have hu₂' : p.1 • ω.out = y₂ :=
                (Finset.mem_filter.mp (Finset.mem_product.mp hprod).1).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
              · have hp2 : p.2.1 • ω.out = ω.out := p.2.2
                rw [← hu₁', ← mul_smul, mul_assoc, inv_mul_cancel, mul_one, mul_smul, hp2, hu₂']
              · have hc : p.1 * (p.2.1 * (u₁⁻¹ * a₁ * u₁) * p.2.1⁻¹) * p.1⁻¹ =
                    p.1 * (p.1⁻¹ * a₂ * p.1) * p.1⁻¹ := by rw [heq]
                have hL : p.1 * (p.2.1 * (u₁⁻¹ * a₁ * u₁) * p.2.1⁻¹) * p.1⁻¹ =
                    (p.1 * p.2.1 * u₁⁻¹) * a₁ * (p.1 * p.2.1 * u₁⁻¹)⁻¹ := by group
                have hR : p.1 * (p.1⁻¹ * a₂ * p.1) * p.1⁻¹ = a₂ := by group
                exact hL.symm.trans (hc.trans hR)
          have hfcard : ∀ h ∈ Hgood,
              (pairs.filter fun p : K × ↥S => p.1 * p.2.1 * u₁⁻¹ = h).card =
                Fintype.card ↥S := fun h hh => by
            rcases (Finset.mem_filter.mp hh).2 with ⟨hhy, hha⟩
            rw [← Finset.card_univ]
            refine Finset.card_bij (fun p _ => p.2)
              (fun _ _ => Finset.mem_univ _)
              (fun p₁ hp₁ p₂ hp₂ hs => by
                have h1 := (Finset.mem_filter.mp hp₁).2
                have h2 := (Finset.mem_filter.mp hp₂).2
                refine Prod.ext ?_ hs
                have h1' : p₁.1 = h * u₁ * p₁.2.1⁻¹ := by rw [← h1]; group
                have h2' : p₂.1 = h * u₁ * p₂.2.1⁻¹ := by rw [← h2]; group
                rw [h1', h2', hs])
              (fun s _ => ⟨(h * u₁ * s.1⁻¹, s), Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                  ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                    have hs_inv : s.1⁻¹ • ω.out = ω.out := (S.inv_mem s.2)
                    rw [mul_smul, hs_inv, mul_smul, hu₁', hhy]⟩, Finset.mem_univ s⟩, by
                  calc
                    s.1 * (u₁⁻¹ * a₁ * u₁) * s.1⁻¹
                      = (h * u₁ * s.1⁻¹)⁻¹ * (h * a₁ * h⁻¹) * (h * u₁ * s.1⁻¹) := by group
                    _ = (h * u₁ * s.1⁻¹)⁻¹ * a₂ * (h * u₁ * s.1⁻¹) := by rw [hha]⟩,
                  by group⟩, rfl⟩)
          rw [hfib, Finset.sum_congr rfl hfcard, Finset.sum_const, smul_eq_mul, mul_comm]
        rw [Finset.sum_congr rfl hinner_const, Finset.sum_const, hcardF₁, nsmul_eq_mul]
        field_simp [hS0]; rfl
      · rw [if_neg hω]
        refine Finset.sum_eq_zero fun ρ _ => ?_
        have hno : ∀ u₁ : K, u₁ • ω.out ≠ y₁ := fun u₁ hu₁ => hω <| by
          rw [← Quotient.out_eq ω]
          have hrel : MulAction.orbitRel K X ω.out y₁ :=
            ⟨u₁⁻¹, by dsimp only; rw [← hu₁, inv_smul_smul]⟩
          exact Quotient.sound hrel
        have hz1 : (∑ u₁ : K, if h₁ : u₁ • ω.out = y₁ ∧
            u₁⁻¹ * a₁ * u₁ ∈ MulAction.stabilizer K ω.out then
            ρ.rep.character ⟨u₁⁻¹ * a₁ * u₁, h₁.2⟩ else 0) = 0 :=
          Finset.sum_eq_zero fun u₁ _ => dif_neg fun h => hno u₁ h.1
        rw [hz1, mul_zero, zero_mul]
    simp_rw [hω_sum]
    rw [Finset.sum_eq_single ω₁]
    · simp
    · intro ω _ hω; simp [hω]
    · intro hω; exact False.elim (hω (Finset.mem_univ ω₁))
  · rw [if_neg hfix]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases h1 : a₁ • y₁ = y₁
    · have h2 : a₂ • y₂ ≠ y₂ := fun h2 => hfix ⟨h1, h2⟩
      have h2' : a₂⁻¹ • y₂ ≠ y₂ := fun h => h2 (by rw [inv_smul_eq_iff] at h; exact h.symm)
      unfold EquivBundle.fiberTrace
      rw [dif_neg h2', mul_zero]
    · unfold EquivBundle.fiberTrace
      rw [dif_neg h1, zero_mul]

/-- Closed commuting-pair formula for the trace of any equivariant vector bundle class `1 ⊗ [V]`
on Lusztig's new module `E_{H, H'}(X)`:
`tr([V] | E_{H, H'}(X)) = |H'|⁻¹ ∑_{a ∈ H, z ∈ H', az = za} ∑_{x ∈ X^a} tr(a | V_{(x, z • x)})`. -/
private lemma conjClass_card_fiber {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (c : ConjClass G) (a : G) (hac : (Quotient.mk (conjSetoid G) a : ConjClass G) = c) :
    (Finset.univ.filter fun u : G => u⁻¹ * c.rep * u = a).card =
      Fintype.card ↥(Centralizer G c.rep) := by
  rcases Quotient.exact ((Quotient.out_eq c).trans hac.symm) with ⟨v₀, hv₀⟩
  have hv₀' : v₀ * c.rep * v₀⁻¹ = a := hv₀
  rw [← Finset.card_univ]
  exact Finset.card_bij
    (fun u hu => ⟨u * v₀, mem_centralizer_elem.mpr <| by
      have h1 : u⁻¹ * c.rep * u = v₀ * c.rep * v₀⁻¹ :=
        (Finset.mem_filter.mp hu).2.trans hv₀'.symm
      have hA : c.rep * (u * v₀) = u * (u⁻¹ * c.rep * u) * v₀ := by
        simp only [mul_assoc, mul_inv_cancel_left]
      have hB : u * (v₀ * c.rep * v₀⁻¹) * v₀ = u * v₀ * c.rep := by
        simp only [mul_assoc, inv_mul_cancel, mul_one]
      exact hA.trans ((congrArg (fun t => u * t * v₀) h1).trans hB)⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => mul_right_cancel (congrArg Subtype.val h))
    (fun z _ => ⟨z.1 * v₀⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hz : z.1⁻¹ * c.rep * z.1 = c.rep := by
        rw [mul_assoc, mem_centralizer_elem.mp z.2, ← mul_assoc, inv_mul_cancel, one_mul]
      have hA : (z.1 * v₀⁻¹)⁻¹ * c.rep * (z.1 * v₀⁻¹) = v₀ * (z.1⁻¹ * c.rep * z.1) * v₀⁻¹ := by
        simp only [mul_inv_rev, inv_inv, mul_assoc]
      rw [hA, hz, hv₀']⟩, Subtype.ext (inv_mul_cancel_right z.1 v₀)⟩)

private lemma conjClass_avg_sum {G : Type} [Group G] [Fintype G] (f : G → ℂ) :
    (∑ c : ConjClass G, (Fintype.card ↥(Centralizer G c.rep) : ℂ)⁻¹ *
      ∑ u : G, f (u⁻¹ * c.rep * u)) = ∑ a : G, f a := by
  classical
  have hsplit : ∀ (c : ConjClass G) (u : G), f (u⁻¹ * c.rep * u) =
      ∑ a : G, if u⁻¹ * c.rep * u = a then f a else 0 := fun c u => by
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  have hterm : ∀ c : ConjClass G,
      (Fintype.card ↥(Centralizer G c.rep) : ℂ)⁻¹ * (∑ u : G, f (u⁻¹ * c.rep * u)) =
      ∑ a : G, if (Quotient.mk (conjSetoid G) a : ConjClass G) = c then f a else 0 := fun c => by
    have hZ0 : (Fintype.card ↥(Centralizer G c.rep) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp_rw [hsplit c]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    by_cases hac : (Quotient.mk (conjSetoid G) a : ConjClass G) = c
    · rw [if_pos hac, conjClass_card_fiber c a hac, inv_mul_cancel_left₀ hZ0]
    · rw [if_neg hac]
      have hemp : (Finset.univ.filter fun u : G => u⁻¹ * c.rep * u = a) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun u _ hu => hac <|
          have hr : (conjSetoid G).r a c.rep := ⟨u, by rw [← hu]; group⟩
          (Quotient.sound hr).trans (Quotient.out_eq c)
      rw [hemp, Finset.card_empty, Nat.cast_zero, zero_mul, mul_zero]
  refine (Finset.sum_congr rfl fun c _ => hterm c).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  let ca : ConjClass G := Quotient.mk (conjSetoid G) a
  refine (Finset.sum_eq_single ca (fun c _ hc => if_neg (Ne.symm hc))
    (fun h => False.elim (h (Finset.mem_univ ca)))).trans (if_pos rfl)

private lemma trace_lusztigNewModule_closedForm (G X : Type) [Group G] [Fintype G] [Fintype X]
    [MulAction G X] [DecidableEq G] [DecidableEq X] (H H' : Subgroup G) [Fintype ↥H']
    [DecidablePred (· ∈ H)] [DecidablePred (· ∈ H')] (hpair : IsNormalPair H H')
    (V : EquivBundle G (X × X)) :
    LinearMap.trace ℂ (LusztigNewModule G X H H' hpair)
      (DistribSMul.toLinearMap ℂ (LusztigNewModule G X H H' hpair) (KGAlgebra.classOf V)) =
      (Fintype.card ↥H' : ℂ)⁻¹ *
        ∑ a : G, ∑ z : G,
          if a ∈ H ∧ z ∈ H' ∧ a * z = z * a then
            ∑ x : FixedPt X a, V.fiberTrace a (x.1, z • x.1)
          else 0 := by
  classical
  rw [trace_lusztigNewModule_classOf]
  refine (Fintype.sum_sigma (f := fun p : LusztigPair G =>
    (lusztigMultiplicity G H H' hpair p : ℂ) *
      LinearMap.trace ℂ (simpleKGModuleSpace G X p)
        (simpleKGAlgHom G X p (KGAlgebra.classOf V)))).trans ?_
  have hts : ∀ (c : ConjClass G) (ρ : IrredRep ↥(Centralizer G c.rep)),
      LinearMap.trace ℂ (simpleKGModuleSpace G X ⟨c, ρ⟩)
        (simpleKGAlgHom G X ⟨c, ρ⟩ (KGAlgebra.classOf V)) =
      (Fintype.card ↥(Centralizer G c.rep) : ℂ)⁻¹ *
        ∑ z : ↥(Centralizer G c.rep), ρ.character z⁻¹ *
          ∑ x : FixedPt X c.rep, V.fiberTrace c.rep (x.1, z.1 • x.1) :=
    fun c ρ => trace_simpleKGModule_classOf ⟨c, ρ⟩ V
  simp_rw [hts]
  have hcoll : ∀ c : ConjClass G,
      (∑ ρ : IrredRep ↥(Centralizer G c.rep),
        (lusztigMultiplicity G H H' hpair ⟨c, ρ⟩ : ℂ) *
          ((Fintype.card ↥(Centralizer G c.rep) : ℂ)⁻¹ *
            ∑ z : ↥(Centralizer G c.rep), ρ.character z⁻¹ *
              ∑ x : FixedPt X c.rep, V.fiberTrace c.rep (x.1, z.1 • x.1))) =
      (Fintype.card ↥H' : ℂ)⁻¹ *
        ((Fintype.card ↥(Centralizer G c.rep) : ℂ)⁻¹ *
          ∑ u : G, ∑ z : ↥(Centralizer G c.rep),
            if u⁻¹ * c.rep * u ∈ H ∧ u⁻¹ * z.1 * u ∈ H' then
              ∑ x : FixedPt X c.rep, V.fiberTrace c.rep (x.1, z.1 • x.1)
            else 0) := fun c => by
    let S := lusztigCosetImageRep G H H' hpair c.rep
    have hS_inv : ∀ z : ↥(Centralizer G c.rep),
        (∑ ρ : IrredRep ↥(Centralizer G c.rep),
          (ρ.multiplicity S : ℂ) * ρ.character z⁻¹) =
        (Fintype.card ↥H' : ℂ)⁻¹ *
          ((Finset.univ.filter fun u : G =>
            u⁻¹ * c.rep * u ∈ H ∧ u⁻¹ * z.1 * u ∈ H').card : ℂ) := fun z => by
      rw [← character_eq_sum_irred S z⁻¹, lusztigCosetImageRep_character]
      congr 1; congr 1
      refine Finset.card_bij (fun u _ => u) (fun u hu => ?_) (fun _ _ _ _ h => h)
        (fun u hu => ⟨u, ?_, rfl⟩)
      · rcases (Finset.mem_filter.mp hu).2 with ⟨h1, h2⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, ?_⟩
        have he : u⁻¹ * z.1⁻¹ * u = (u⁻¹ * z.1 * u)⁻¹ := by group
        change u⁻¹ * z.1⁻¹ * u ∈ H' at h2; rwa [he, Subgroup.inv_mem_iff] at h2
      · rcases (Finset.mem_filter.mp hu).2 with ⟨h1, h2⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, ?_⟩
        have he : u⁻¹ * z.1⁻¹ * u = (u⁻¹ * z.1 * u)⁻¹ := by group
        change u⁻¹ * z.1⁻¹ * u ∈ H'; rwa [he, Subgroup.inv_mem_iff]
    calc
      ∑ ρ : IrredRep ↥(Centralizer G c.rep),
          (ρ.multiplicity S : ℂ) *
            ((Fintype.card ↥(Centralizer G c.rep) : ℂ)⁻¹ *
              ∑ z : ↥(Centralizer G c.rep), ρ.character z⁻¹ *
                ∑ x : FixedPt X c.rep, V.fiberTrace c.rep (x.1, z.1 • x.1))
        = (Fintype.card ↥(Centralizer G c.rep) : ℂ)⁻¹ *
            ∑ z : ↥(Centralizer G c.rep),
              (∑ ρ : IrredRep ↥(Centralizer G c.rep),
                (ρ.multiplicity S : ℂ) * ρ.character z⁻¹) *
              (∑ x : FixedPt X c.rep, V.fiberTrace c.rep (x.1, z.1 • x.1)) := by
          have hpull : ∀ ρ : IrredRep ↥(Centralizer G c.rep),
              (lusztigMultiplicity G H H' hpair ⟨c, ρ⟩ : ℂ) *
                ((Fintype.card ↥(Centralizer G c.rep) : ℂ)⁻¹ *
                  ∑ z : ↥(Centralizer G c.rep), ρ.character z⁻¹ *
                    ∑ x : FixedPt X c.rep, V.fiberTrace c.rep (x.1, z.1 • x.1)) =
              (Fintype.card ↥(Centralizer G c.rep) : ℂ)⁻¹ *
                ∑ z : ↥(Centralizer G c.rep),
                  ((lusztigMultiplicity G H H' hpair ⟨c, ρ⟩ : ℂ) * ρ.character z⁻¹) *
                    ∑ x : FixedPt X c.rep, V.fiberTrace c.rep (x.1, z.1 • x.1) := fun ρ => by
            rw [← mul_assoc, mul_comm _ (Fintype.card ↥(Centralizer G c.rep) : ℂ)⁻¹, mul_assoc,
              Finset.mul_sum]
            exact congrArg _ (Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm)
          refine (Finset.sum_congr rfl fun ρ _ => hpull ρ).trans ?_
          rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun z _ => (Finset.sum_mul _ _ _).symm
      _ = (Fintype.card ↥H' : ℂ)⁻¹ *
            ((Fintype.card ↥(Centralizer G c.rep) : ℂ)⁻¹ *
              ∑ u : G, ∑ z : ↥(Centralizer G c.rep),
                if u⁻¹ * c.rep * u ∈ H ∧ u⁻¹ * z.1 * u ∈ H' then
                  ∑ x : FixedPt X c.rep, V.fiberTrace c.rep (x.1, z.1 • x.1)
                else 0) := by
          simp_rw [hS_inv]
          rw [← mul_assoc, mul_comm (Fintype.card ↥H' : ℂ)⁻¹, mul_assoc]; congr 1
          simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun u _ => by
            by_cases h : u⁻¹ * c.rep * u ∈ H ∧ u⁻¹ * z.1 * u ∈ H'
            · have h' : u⁻¹ * (c.rep * u) ∈ H ∧ u⁻¹ * (z.1 * u) ∈ H' := by
                simpa only [mul_assoc] using h
              simp only [h', and_self, ↓reduceIte, Nat.cast_one, one_mul]
            · have h' : ¬(u⁻¹ * (c.rep * u) ∈ H ∧ u⁻¹ * (z.1 * u) ∈ H') := fun k =>
                h (by simpa only [mul_assoc] using k)
              simp only [h', ↓reduceIte, Nat.cast_zero, zero_mul]
  simp_rw [hcoll, ← Finset.mul_sum]; congr 1
  let innerA : G → ℂ := fun a =>
    ∑ z : G, if a ∈ H ∧ z ∈ H' ∧ a * z = z * a then
      ∑ x : FixedPt X a, V.fiberTrace a (x.1, z • x.1) else 0
  have hu_eq : ∀ (c : ConjClass G) (u : G),
      (∑ z : ↥(Centralizer G c.rep),
        if u⁻¹ * c.rep * u ∈ H ∧ u⁻¹ * z.1 * u ∈ H' then
          ∑ x : FixedPt X c.rep, V.fiberTrace c.rep (x.1, z.1 • x.1)
        else 0) = innerA (u⁻¹ * c.rep * u) := fun c u => by
    let a := u⁻¹ * c.rep * u
    have hfx_eq : ∀ z : ↥(Centralizer G c.rep),
        (∑ x : FixedPt X c.rep, V.fiberTrace c.rep (x.1, z.1 • x.1)) =
          ∑ x' : FixedPt X a, V.fiberTrace a (x'.1, (u⁻¹ * z.1 * u) • x'.1) := fun z =>
      Finset.sum_bij
        (fun x _ => ⟨u⁻¹ • x.1, by
          change (u⁻¹ * c.rep * u) • (u⁻¹ • x.1) = u⁻¹ • x.1
          rw [mul_smul, mul_smul, smul_inv_smul, x.2]⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Subtype.ext (MulAction.injective u⁻¹ (congrArg Subtype.val h)))
        (fun x' _ => ⟨⟨u • x'.1, by
          have hx' : (u⁻¹ * c.rep * u) • x'.1 = x'.1 := x'.2
          rwa [mul_smul, mul_smul, inv_smul_eq_iff] at hx'⟩,
          Finset.mem_univ _, Subtype.ext (inv_smul_smul u x'.1)⟩)
        (fun x _ => by
          have hp : (u⁻¹ • x.1, (u⁻¹ * z.1 * u) • (u⁻¹ • x.1)) = u⁻¹ • (x.1, z.1 • x.1) :=
            Prod.ext rfl (by change (u⁻¹ * z.1 * u) • (u⁻¹ • x.1) = u⁻¹ • (z.1 • x.1)
                             rw [mul_smul, mul_smul, smul_inv_smul])
          have hconj : u⁻¹⁻¹ * a * u⁻¹ = c.rep := by dsimp [a]; group
          rw [hp, fiberTrace_conj, hconj])
    simp_rw [hfx_eq]; dsimp only [innerA]; rw [← Finset.sum_filter, ← Finset.sum_filter]
    exact Finset.sum_bij (fun z _ => u⁻¹ * z.1 * u)
      (fun z hz => by
        rcases (Finset.mem_filter.mp hz).2 with ⟨haH, hzH'⟩
        have hzc := mem_centralizer_elem.mp z.2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, haH, hzH', ?_⟩
        calc
          a * (u⁻¹ * z.1 * u) = u⁻¹ * (c.rep * z.1) * u := by dsimp [a]; group
          _ = u⁻¹ * (z.1 * c.rep) * u := by rw [hzc]
          _ = (u⁻¹ * z.1 * u) * a := by dsimp [a]; group)
      (fun z₁ _ z₂ _ h => Subtype.ext <| by
        have hc : u * (u⁻¹ * z₁.1 * u) * u⁻¹ = u * (u⁻¹ * z₂.1 * u) * u⁻¹ := by rw [h]
        have hgrp : ∀ x y : G, x * (x⁻¹ * y * x) * x⁻¹ = y := fun _ _ => by group
        exact (hgrp u z₁.1).symm.trans (hc.trans (hgrp u z₂.1)))
      (fun z' hz' => by
        rcases (Finset.mem_filter.mp hz').2 with ⟨haH, _, hcomm⟩
        refine ⟨⟨u * z' * u⁻¹, mem_centralizer_elem.mpr <| by
          have hc : u * (a * z') * u⁻¹ = u * (z' * a) * u⁻¹ := by rw [hcomm]
          have hL : u * (a * z') * u⁻¹ = c.rep * (u * z' * u⁻¹) := by dsimp [a]; group
          have hR : u * (z' * a) * u⁻¹ = u * z' * u⁻¹ * c.rep := by dsimp [a]; group
          exact hL.symm.trans (hc.trans hR)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, haH, by
            have he : u⁻¹ * (u * z' * u⁻¹) * u = z' := by group
            rwa [he]⟩, by group⟩)
      (fun _ _ => rfl)
  simp_rw [hu_eq]
  exact conjClass_avg_sum innerA

/-- **Main Theorem (Integral Positivity for All Finite Groups and All Normal Subgroup Pairs).**
For EVERY finite group `G`, EVERY finite `G`-set `X`, and EVERY normal subgroup pair `H ⊴ H' ≤ G`,
Lusztig's new module `E_{H, H'}(X)` over `ℂ ⊗_ℤ K_G(X × X)` is *integrally positive*: it admits a
finite `ℂ`-basis in which EVERY element of Lusztig's canonical vector-bundle basis `0.1(a)` — and in
fact EVERY equivariant vector-bundle class `1 ⊗ [V]` — acts by a matrix with entries in
`ℕ = ℤ_{≥ 0}`. -/
theorem lusztigNewModule_integrallyPositive (G X : Type) [Group G] [Fintype G] [Fintype X]
    [MulAction G X] (H H' : Subgroup G) (hpair : IsNormalPair H H') :
    IsIntegrallyPositiveModule (KGAlgebra G X) (canonicalBasisSet G X)
      (LusztigNewModule G X H H' hpair) := by
  classical
  -- Step 1: Build the `H'`-permutation representation on `M = ℂ ⊗_ℤ K_H(X)` with canonical basis
  -- `B_H(X) = IrredBundleClass ↥H X`.
  let B := IrredBundleClass ↥H X
  let M := TensorProduct ℤ ℂ (KGGroup ↥H X)
  let bM : Module.Basis B ℂ M := kgTensorBasis ↥H X
  let smulB : ↥H' → B → B := hprimePermSmul hpair
  have hsmulB_one : ∀ b : B, smulB 1 b = b := hprimePermSmul_one hpair
  have hsmulB_mul : ∀ (k₁ k₂ : ↥H') (b : B), smulB (k₁ * k₂) b = smulB k₁ (smulB k₂ b) :=
    hprimePermSmul_mul hpair
  have hsmulB_inv : ∀ (k : ↥H') (b : B), smulB k⁻¹ (smulB k b) = b := fun k b => by
    rw [← hsmulB_mul, inv_mul_cancel, hsmulB_one]
  have hsmulB_inv' : ∀ (k : ↥H') (b : B), smulB k (smulB k⁻¹ b) = b := fun k b => by
    rw [← hsmulB_mul, mul_inv_cancel, hsmulB_one]
  have hnorm : ∀ (k : ↥H') (h : G), h ∈ H → k.1⁻¹ * h * k.1 ∈ H := hprimeConj_mem hpair
  have hsmulB_rep : ∀ (k : ↥H') (b : B),
      Nonempty (EquivBundleEquiv (smulB k b).rep (b.rep.conjPush H k.1 (hnorm k))) := fun k b => by
    have hmk : smulB k b = Quotient.mk (irredBundleSetoid ↥H X)
        ⟨b.rep.conjPush H k.1 (hnorm k),
          conjPush_isIrreducible H k.1 (hnorm k) (fun h hh => hpair.2 h hh k.1 k.2)
            (Quotient.out b).2⟩ := by
      conv_lhs => rw [← Quotient.out_eq b]
      rfl
    exact Quotient.exact ((Quotient.out_eq (smulB k b)).trans hmk)
  let ρH' : ↥H' → M →ₗ[ℂ] M := fun k => bM.constr ℂ fun b => bM (smulB k b)
  have hρ_basis : ∀ (k : ↥H') (b : B), ρH' k (bM b) = bM (smulB k b) :=
    fun k b => bM.constr_basis ℂ _ b
  have hρ_repr : ∀ (k : ↥H') (m : M) (b : B),
      bM.repr (ρH' k m) b = bM.repr m (smulB k⁻¹ b) := fun k m b => by
    have hm : ρH' k m = ∑ b' : B, (bM.repr m b') • bM (smulB k b') := by
      conv_lhs => rw [← bM.sum_repr m, map_sum]
      exact Finset.sum_congr rfl fun b' _ => by rw [map_smul, hρ_basis]
    rw [hm, map_sum, Finsupp.finsetSum_apply]
    simp_rw [map_smul, bM.repr_self, Finsupp.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (smulB k⁻¹ b)]
    · rw [hsmulB_inv', Finsupp.single_eq_same, mul_one]
    · intro b' _ hb'
      have hne : smulB k b' ≠ b := fun he => hb' (by rw [← he, hsmulB_inv])
      rw [Finsupp.single_eq_of_ne (Ne.symm hne), mul_zero]
    · intro hb; exact False.elim (hb (Finset.mem_univ _))
  -- Step 2: Left convolution `khModuleAlgHom G X H` has `ℕ` matrix entries and commutes with `H'`.
  let actKG := khModuleAlgHom G X H
  have hact_classOf : ∀ (V : EquivBundle G (X × X)) (F : EquivBundle ↥H X),
      actKG (KGAlgebra.classOf V) ((1 : ℂ) ⊗ₜ[ℤ] KGGroup.classOf F) =
        (1 : ℂ) ⊗ₜ[ℤ] KGGroup.classOf (V.convAct H F) := fun V F => by
    have h1 : actKG (KGAlgebra.classOf V) ((1 : ℂ) ⊗ₜ[ℤ] KGGroup.classOf F) =
        (1 : ℂ) ⊗ₜ[ℤ] khConvActHom G X H (KGRing.classOf V) (KGGroup.classOf F) :=
      LinearMap.congr_fun (one_smul ℂ _) ((1 : ℂ) ⊗ₜ[ℤ] KGGroup.classOf F)
    have hkh : khConvActHom G X H (KGRing.classOf V) (KGGroup.classOf F) =
        KGGroup.classOf (V.convAct H F) := khConvActHom_classOf G X H V F
    exact h1.trans (congrArg ((1 : ℂ) ⊗ₜ[ℤ] ·) hkh)
  have hact_entry : ∀ (V : EquivBundle G (X × X)) (b₁ b₂ : B),
      bM.repr (actKG (KGAlgebra.classOf V) (bM b₂)) b₁ =
        (b₁.multiplicity (V.convAct H b₂.rep) : ℂ) := fun V b₁ b₂ => by
    rw [kgTensorBasis_apply, hact_classOf, kgTensorBasis_repr_classOf]
  have hact_comm : ∀ (V : EquivBundle G (X × X)) (k : ↥H'),
      (actKG (KGAlgebra.classOf V)).comp (ρH' k) =
        (ρH' k).comp (actKG (KGAlgebra.classOf V)) := fun V k => by
    refine bM.ext fun b => ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, hρ_basis]
    rcases hsmulB_rep k b with ⟨ekb⟩
    have hLHS : actKG (KGAlgebra.classOf V) (bM (smulB k b)) =
        (1 : ℂ) ⊗ₜ[ℤ] KGGroup.classOf ((V.convAct H b.rep).conjPush H k.1 (hnorm k)) := by
      rw [kgTensorBasis_apply, hact_classOf]
      congr 1
      have he1 : EquivBundleEquiv (V.convAct H (smulB k b).rep)
          (V.convAct H (b.rep.conjPush H k.1 (hnorm k))) :=
        { app := fun x => LinearEquiv.piCongrRight fun y =>
            TensorProduct.congr (LinearEquiv.refl ℂ _) (ekb.app y)
          comm := fun h x x' hx f => funext fun y => by
            let pxy : h.1 • (x, h⁻¹ • y) = (x', y) := Prod.ext hx (smul_inv_smul h.1 y)
            let py : h • (h⁻¹ • y) = y := smul_inv_smul h y
            change (TensorProduct.congr (LinearEquiv.refl ℂ (V.fiber (x', y)))
                (ekb.app y)).toLinearMap.comp
                (TensorProduct.map (V.transport h.1 _ _ pxy) ((smulB k b).rep.transport h _ _ py))
                (f (h⁻¹ • y)) =
              (TensorProduct.map (V.transport h.1 _ _ pxy)
                ((b.rep.conjPush H k.1 (hnorm k)).transport h _ _ py)).comp
                (TensorProduct.congr (LinearEquiv.refl ℂ (V.fiber (x, h⁻¹ • y)))
                  (ekb.app (h⁻¹ • y))).toLinearMap (f (h⁻¹ • y))
            refine LinearMap.congr_fun (TensorProduct.ext' fun v w => ?_) (f (h⁻¹ • y))
            exact congrArg (V.transport h.1 _ _ pxy v ⊗ₜ[ℂ] ·) (ekb.comm h (h⁻¹ • y) y py w) }
      exact kgGroup_classOf_equiv (he1.trans (conjPushConvActEquiv H k.1 (hnorm k) V b.rep).symm)
    have hpush_basis : ∀ b' : B,
        ρH' k (bM b') = (1 : ℂ) ⊗ₜ[ℤ] KGGroup.classOf (b'.rep.conjPush H k.1 (hnorm k)) :=
      fun b' => by
        rw [hρ_basis, kgTensorBasis_apply]
        rcases hsmulB_rep k b' with ⟨e'⟩
        exact congrArg ((1 : ℂ) ⊗ₜ[ℤ] ·) (kgGroup_classOf_equiv e')
    have hRHS : ρH' k (actKG (KGAlgebra.classOf V) (bM b)) =
        (1 : ℂ) ⊗ₜ[ℤ] KGGroup.classOf ((V.convAct H b.rep).conjPush H k.1 (hnorm k)) := by
      conv_lhs => rw [← bM.sum_repr (actKG (KGAlgebra.classOf V) (bM b)), map_sum]
      simp_rw [hact_entry V _ b, map_smul, hpush_basis]
      have hexp : KGGroup.classOf (V.convAct H b.rep) =
          ∑ b' : B, (b'.multiplicity (V.convAct H b.rep) : ℤ) • KGGroup.classOf b'.rep :=
        ((kgGroupEquivFun ↥H X).symm_apply_apply (KGGroup.classOf (V.convAct H b.rep))).symm
      let pushHom : KGGroup ↥H X →+ KGGroup ↥H X := by
        let fh : FreeAbelianGroup (Quotient (bundleSetoid ↥H X)) →+ KGGroup ↥H X :=
          FreeAbelianGroup.lift fun q =>
            Quotient.liftOn q (fun F => KGGroup.classOf (F.conjPush H k.1 (hnorm k)))
              fun F₁ F₂ ⟨e⟩ => kgGroup_classOf_equiv
                { app := fun x => e.app (k.1⁻¹ • x)
                  comm := fun h x y hxy v =>
                    e.comm ⟨k.1⁻¹ * h.1 * k.1, hnorm k h.1 h.2⟩ _ _ _ v }
        refine QuotientAddGroup.lift (kgRelSubgroup ↥H X) fh ?_
        unfold kgRelSubgroup; rw [AddSubgroup.closure_le]
        rintro _ ⟨F₁, F₂, F₃, hses, rfl⟩
        rcases bundle_shortExact_splits hses with ⟨e⟩
        rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, map_sub]
        change KGGroup.classOf (F₂.conjPush H k.1 (hnorm k)) -
          KGGroup.classOf (F₁.conjPush H k.1 (hnorm k)) -
          KGGroup.classOf (F₃.conjPush H k.1 (hnorm k)) = 0
        have he' : EquivBundleEquiv (F₂.conjPush H k.1 (hnorm k))
            ((F₁.conjPush H k.1 (hnorm k)).directSum (F₃.conjPush H k.1 (hnorm k))) :=
          { app := fun x => e.app (k.1⁻¹ • x)
            comm := fun h x y hxy v => e.comm ⟨k.1⁻¹ * h.1 * k.1, hnorm k h.1 h.2⟩ _ _ _ v }
        rw [kgGroup_classOf_equiv he', kgGroup_classOf_directSum]; abel
      have hpush_eq : KGGroup.classOf ((V.convAct H b.rep).conjPush H k.1 (hnorm k)) =
          ∑ b' : B, (b'.multiplicity (V.convAct H b.rep) : ℤ) •
            KGGroup.classOf (b'.rep.conjPush H k.1 (hnorm k)) := by
        change pushHom (KGGroup.classOf (V.convAct H b.rep)) = _
        rw [hexp, map_sum]
        refine Finset.sum_congr rfl fun b' _ => map_zsmul pushHom _ _
      rw [hpush_eq, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun b' _ => by
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
        congr 1
        simp [zsmul_eq_mul]
    exact hLHS.trans hRHS.symm
  have hact_comm_all : ∀ (t : KGAlgebra G X) (k : ↥H') (m : M),
      actKG t (ρH' k m) = ρH' k (actKG t m) := fun t k m => by
    let bA := kgTensorBasis G (X × X)
    have ht : t = ∑ a : IrredBundleClass G (X × X),
        (bA.repr t a) • KGAlgebra.classOf a.rep :=
      (bA.sum_repr t).symm.trans (Finset.sum_congr rfl fun a _ => by rw [kgTensorBasis_apply]; rfl)
    rw [ht, map_sum, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun a _ => by
      simp only [map_smul, LinearMap.smul_apply]
      exact congrArg (_ • ·) (LinearMap.congr_fun (hact_comm a.rep k) m)
  -- Step 3: Form the `(H'/H)`-invariant submodule `P = M^{H'}` and its orbit-sum `ℂ`-basis `bP`,
  -- on which EVERY bundle class `1 ⊗ [V]` acts with `ℕ` matrix entries!
  let P : Submodule ℂ M :=
    { carrier := {m : M | ∀ k : ↥H', ρH' k m = m}
      zero_mem' := fun k => map_zero (ρH' k)
      add_mem' := fun h₁ h₂ k => by rw [map_add, h₁ k, h₂ k]
      smul_mem' := fun c m hm k => by rw [map_smul, hm k] }
  let modP : Module (KGAlgebra G X) ↥P :=
    { smul := fun t u => ⟨actKG t u.1, fun k => by rw [← hact_comm_all, u.2 k]⟩
      one_smul := fun u => Subtype.ext (by change actKG 1 u.1 = u.1; rw [map_one]; rfl)
      mul_smul := fun t₁ t₂ u => Subtype.ext
        (by change actKG (t₁ * t₂) u.1 = actKG t₁ (actKG t₂ u.1); rw [map_mul]; rfl)
      smul_zero := fun t => Subtype.ext (map_zero (actKG t))
      smul_add := fun t u₁ u₂ => Subtype.ext (map_add (actKG t) u₁.1 u₂.1)
      add_smul := fun t₁ t₂ u => Subtype.ext
        (by change actKG (t₁ + t₂) u.1 = actKG t₁ u.1 + actKG t₂ u.1; rw [map_add]; rfl)
      zero_smul := fun u => Subtype.ext (by change actKG 0 u.1 = 0; rw [map_zero]; rfl) }
  let towP : @IsScalarTower ℂ (KGAlgebra G X) ↥P _ modP.toSMul _ :=
    @IsScalarTower.mk ℂ (KGAlgebra G X) ↥P _ modP.toSMul _ fun c t u =>
      Subtype.ext (by change actKG (c • t) u.1 = c • actKG t u.1; rw [map_smul]; rfl)
  let orbSetoid : Setoid B :=
    { r := fun b₁ b₂ => ∃ k : ↥H', smulB k b₂ = b₁
      iseqv := ⟨fun b => ⟨1, hsmulB_one b⟩,
        fun ⟨k, hk⟩ => ⟨k⁻¹, by rw [← hk, hsmulB_inv]⟩,
        fun ⟨k₁, h₁⟩ ⟨k₂, h₂⟩ => ⟨k₁ * k₂, by rw [hsmulB_mul, h₂, h₁]⟩⟩ }
  let Orb := Quotient orbSetoid
  let mkOrb : B → Orb := Quotient.mk orbSetoid
  let orbSum : Orb → ↥P := fun ω =>
    ⟨∑ b ∈ Finset.univ.filter (fun b : B => mkOrb b = ω), bM b, fun k => by
      rw [map_sum]
      simp_rw [hρ_basis]
      refine Finset.sum_bij (fun b _ => smulB k b)
        (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hrel : mkOrb (smulB k b) = mkOrb b := Quotient.sound ⟨k, rfl⟩
          exact hrel.trans (Finset.mem_filter.mp hb).2⟩)
        (fun b₁ _ b₂ _ h => by simpa only [hsmulB_inv] using congrArg (smulB k⁻¹) h)
        (fun b hb => ⟨smulB k⁻¹ b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hrel : mkOrb (smulB k⁻¹ b) = mkOrb b := Quotient.sound ⟨k⁻¹, rfl⟩
          exact hrel.trans (Finset.mem_filter.mp hb).2⟩, hsmulB_inv' k b⟩)
        (fun _ _ => rfl)⟩
  let eP : ↥P ≃ₗ[ℂ] (Orb → ℂ) :=
    { toFun := fun u ω => bM.repr u.1 ω.out
      invFun := fun f => ∑ ω : Orb, f ω • orbSum ω
      left_inv := fun u => Subtype.ext <| bM.repr.injective <| Finsupp.ext fun b => by
        have hconst : bM.repr u.1 (mkOrb b).out = bM.repr u.1 b := by
          rcases Quotient.exact (Quotient.out_eq (mkOrb b)) with ⟨k, hk⟩
          have hk' : smulB k b = (mkOrb b).out := hk
          have h1 := hρ_repr k u.1 (mkOrb b).out
          have hki : smulB k⁻¹ (mkOrb b).out = b := by rw [← hk', hsmulB_inv]
          rwa [u.2 k, hki] at h1
        have hcv : ((∑ ω : Orb, bM.repr u.1 ω.out • orbSum ω : ↥P) : M) =
            ∑ ω : Orb, bM.repr u.1 ω.out • (orbSum ω).1 := map_sum P.subtype _ Finset.univ
        change bM.repr ((∑ ω : Orb, bM.repr u.1 ω.out • orbSum ω : ↥P) : M) b = bM.repr u.1 b
        rw [hcv]
        simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
        have horb_coord : ∀ ω : Orb, bM.repr (orbSum ω).1 b =
            if mkOrb b = ω then 1 else 0 := fun ω => by
          change bM.repr (∑ b' ∈ Finset.univ.filter (fun b' : B => mkOrb b' = ω), bM b') b = _
          simp only [map_sum, bM.repr_self, Finsupp.finsetSum_apply]
          by_cases h : mkOrb b = ω
          · rw [if_pos h, Finset.sum_eq_single b]
            · exact Finsupp.single_eq_same
            · intro b' _ hb'; exact Finsupp.single_eq_of_ne (Ne.symm hb')
            · intro hb; exact False.elim (hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩))
          · rw [if_neg h]
            exact Finset.sum_eq_zero fun b' hb' =>
              Finsupp.single_eq_of_ne (fun he => h (he.symm ▸ (Finset.mem_filter.mp hb').2))
        simp_rw [horb_coord]
        rw [Finset.sum_eq_single (mkOrb b)]
        · simp [hconst]
        · intro ω _ hω; simp [hω.symm]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      right_inv := fun f => funext fun ω₀ => by
        have hcv : ((∑ ω : Orb, f ω • orbSum ω : ↥P) : M) =
            ∑ ω : Orb, f ω • (orbSum ω).1 := map_sum P.subtype _ Finset.univ
        change bM.repr ((∑ ω : Orb, f ω • orbSum ω : ↥P) : M) ω₀.out = f ω₀
        rw [hcv]
        simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single ω₀]
        · have hc : bM.repr (orbSum ω₀).1 ω₀.out = 1 := by
            change bM.repr (∑ b' ∈ Finset.univ.filter (fun b' : B => mkOrb b' = ω₀), bM b')
              ω₀.out = 1
            simp only [map_sum, bM.repr_self, Finsupp.finsetSum_apply]
            rw [Finset.sum_eq_single ω₀.out]
            · exact Finsupp.single_eq_same
            · intro b' _ hb'; exact Finsupp.single_eq_of_ne (Ne.symm hb')
            · intro hm
              exact False.elim (hm (Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, Quotient.out_eq ω₀⟩))
          rw [hc, mul_one]
        · intro ω _ hω
          have hc : bM.repr (orbSum ω).1 ω₀.out = 0 := by
            change bM.repr (∑ b' ∈ Finset.univ.filter (fun b' : B => mkOrb b' = ω), bM b')
              ω₀.out = 0
            simp only [map_sum, bM.repr_self, Finsupp.finsetSum_apply]
            refine Finset.sum_eq_zero fun b' hb' => Finsupp.single_eq_of_ne fun he => hω ?_
            exact ((Finset.mem_filter.mp hb').2.symm.trans (congrArg mkOrb he.symm)).trans
              (Quotient.out_eq ω₀)
          rw [hc, mul_zero]
        · intro hm; exact False.elim (hm (Finset.mem_univ ω₀))
      map_add' := fun u₁ u₂ => funext fun ω => by simp
      map_smul' := fun c u => funext fun ω => by simp }
  let bP : Module.Basis Orb ℂ ↥P := (Pi.basisFun ℂ Orb).map eP.symm
  have hbP_apply : ∀ ω : Orb, bP ω = orbSum ω := fun ω => by
    change ∑ ω' : Orb, Pi.basisFun ℂ Orb ω ω' • orbSum ω' = orbSum ω
    rw [Finset.sum_eq_single ω]
    · simp [Pi.basisFun_apply]
    · intro ω' _ hω'; simp [Pi.basisFun_apply, hω']
    · intro hm; exact False.elim (hm (Finset.mem_univ ω))
  have hbP_pos : ∀ (V : EquivBundle G (X × X)) (ω₁ ω₂ : Orb),
      ∃ n : ℕ, (bP.repr (@SMul.smul _ _ modP.toSMul (KGAlgebra.classOf V) (bP ω₂))) ω₁ =
        (n : ℂ) := fun V ω₁ ω₂ => by
    refine ⟨∑ b ∈ Finset.univ.filter (fun b : B => mkOrb b = ω₂),
      ω₁.out.multiplicity (V.convAct H b.rep), ?_⟩
    rw [hbP_apply]
    change bM.repr (actKG (KGAlgebra.classOf V)
      (∑ b ∈ Finset.univ.filter (fun b : B => mkOrb b = ω₂), bM b)) ω₁.out = _
    simp only [map_sum, Finsupp.finsetSum_apply, hact_entry, Nat.cast_sum]
  -- Step 4: Match the trace of every bundle class `1 ⊗ [V]` on `P` and on `E_{H, H'}(X)`.
  let actPLin : KGAlgebra G X → ↥P →ₗ[ℂ] ↥P := fun t =>
    { toFun := fun u => @SMul.smul _ _ modP.toSMul t u
      map_add' := fun u₁ u₂ => Subtype.ext (map_add (actKG t) u₁.1 u₂.1)
      map_smul' := fun c u => Subtype.ext (map_smul (actKG t) c u.1) }
  have htr_eq : ∀ V : EquivBundle G (X × X),
      LinearMap.trace ℂ ↥P (actPLin (KGAlgebra.classOf V)) =
      LinearMap.trace ℂ (LusztigNewModule G X H H' hpair)
        (DistribSMul.toLinearMap ℂ (LusztigNewModule G X H H' hpair) (KGAlgebra.classOf V)) := by
    intro V
    have hH'0 : (Fintype.card ↥H' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hH0 : (Fintype.card ↥H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    -- Compute `tr([V] | P) = |H'|⁻¹ ∑_{k ∈ H'} tr([V] ∘ ρH' k | M)` via Reynolds projection.
    let avg : M →ₗ[ℂ] ↥P :=
      { toFun := fun m =>
          ⟨(Fintype.card ↥H' : ℂ)⁻¹ • ∑ k : ↥H', ρH' k m, fun k₀ => by
            rw [map_smul, map_sum]
            congr 1
            have hmul : ∀ k : ↥H', ρH' k₀ (ρH' k m) = ρH' (k₀ * k) m := fun k => by
              have he : (ρH' k₀).comp (ρH' k) = ρH' (k₀ * k) := bM.ext fun b => by
                simp only [LinearMap.coe_comp, Function.comp_apply, hρ_basis]
                exact congrArg bM (hsmulB_mul k₀ k b).symm
              exact LinearMap.congr_fun he m
            simp_rw [hmul]
            exact Equiv.sum_comp (Equiv.mulLeft k₀) fun k => ρH' k m⟩
        map_add' := fun m₁ m₂ => Subtype.ext (by simp [Finset.sum_add_distrib, smul_add])
        map_smul' := fun c m => Subtype.ext (by
          change (Fintype.card ↥H' : ℂ)⁻¹ • ∑ k : ↥H', ρH' k (c • m) =
            c • ((Fintype.card ↥H' : ℂ)⁻¹ • ∑ k : ↥H', ρH' k m)
          simp_rw [map_smul, ← Finset.smul_sum]
          rw [← mul_smul, ← mul_smul, mul_comm]) }
    have havg_sub : avg.comp P.subtype = LinearMap.id := LinearMap.ext fun u => Subtype.ext <| by
      change (Fintype.card ↥H' : ℂ)⁻¹ • ∑ k : ↥H', ρH' k u.1 = u.1
      have hu : ∀ k : ↥H', ρH' k u.1 = u.1 := u.2
      simp_rw [hu]
      rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
        ← mul_smul, inv_mul_cancel₀ hH'0, one_smul]
    let actVP : ↥P →ₗ[ℂ] ↥P := actPLin (KGAlgebra.classOf V)
    have hcompP : P.subtype.comp (actVP.comp avg) =
        (Fintype.card ↥H' : ℂ)⁻¹ • ∑ k : ↥H', (actKG (KGAlgebra.classOf V)).comp (ρH' k) := by
      refine LinearMap.ext fun m => ?_
      change actKG (KGAlgebra.classOf V) ((Fintype.card ↥H' : ℂ)⁻¹ • ∑ k : ↥H', ρH' k m) = _
      rw [map_smul, map_sum]; simp only [LinearMap.smul_apply, LinearMap.sum_apply]; rfl
    have : Module.Finite ℂ M := Module.Finite.of_basis bM
    have : Module.Finite ℂ ↥P := Module.Finite.of_basis bP
    have htrP1 : LinearMap.trace ℂ ↥P actVP =
        (Fintype.card ↥H' : ℂ)⁻¹ *
          ∑ k : ↥H', LinearMap.trace ℂ M ((actKG (KGAlgebra.classOf V)).comp (ρH' k)) := by
      have h1 : actVP = (actVP.comp avg).comp P.subtype := by
        rw [LinearMap.comp_assoc, havg_sub, LinearMap.comp_id]
      conv_lhs => rw [h1]
      rw [← trace_comp_comm P.subtype (actVP.comp avg), hcompP, map_smul, map_sum, smul_eq_mul]
    -- Compute each `tr([V] ∘ ρH' k | M)` on `bM` and apply bundle second orthogonality.
    have htr_k : ∀ k : ↥H',
        LinearMap.trace ℂ M ((actKG (KGAlgebra.classOf V)).comp (ρH' k)) =
          (Fintype.card ↥H : ℂ)⁻¹ *
            ∑ a : ↥H, ∑ x ∈ Finset.univ.filter (fun x : X => a.1 • x = x),
              ∑ h : ↥H,
                if a.1 * (k.1 * h.1⁻¹) = (k.1 * h.1⁻¹) * a.1 then
                  V.fiberTrace a.1 (x, (k.1 * h.1⁻¹) • x)
                else 0 := fun k => by
      rw [LinearMap.trace_eq_matrix_trace ℂ bM]
      simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, LinearMap.coe_comp,
        Function.comp_apply, hρ_basis, hact_entry]
      have hmult_k : ∀ b : B,
          (b.multiplicity (V.convAct H (smulB k b).rep) : ℂ) =
            (Fintype.card ↥H : ℂ)⁻¹ *
              ∑ a : ↥H, ∑ x ∈ Finset.univ.filter (fun x : X => a.1 • x = x),
                ∑ y : X, V.fiberTrace a.1 (x, y) *
                  (b.rep.fiberTrace ⟨k.1⁻¹ * a.1 * k.1, hnorm k a.1 a.2⟩ (k.1⁻¹ • y) *
                    b.rep.fiberTrace a⁻¹ x) := fun b => by
        rcases hsmulB_rep k b with ⟨ekb⟩
        have he1 : EquivBundleEquiv (V.convAct H (smulB k b).rep)
            (V.convAct H (b.rep.conjPush H k.1 (hnorm k))) :=
          { app := fun x => LinearEquiv.piCongrRight fun y =>
              TensorProduct.congr (LinearEquiv.refl ℂ _) (ekb.app y)
            comm := fun h x x' hx f => funext fun y => by
              let pxy : h.1 • (x, h⁻¹ • y) = (x', y) := Prod.ext hx (smul_inv_smul h.1 y)
              let py : h • (h⁻¹ • y) = y := smul_inv_smul h y
              change (TensorProduct.congr (LinearEquiv.refl ℂ (V.fiber (x', y)))
                  (ekb.app y)).toLinearMap.comp
                  (TensorProduct.map (V.transport h.1 _ _ pxy) ((smulB k b).rep.transport h _ _ py))
                  (f (h⁻¹ • y)) =
                (TensorProduct.map (V.transport h.1 _ _ pxy)
                  ((b.rep.conjPush H k.1 (hnorm k)).transport h _ _ py)).comp
                  (TensorProduct.congr (LinearEquiv.refl ℂ (V.fiber (x, h⁻¹ • y)))
                    (ekb.app (h⁻¹ • y))).toLinearMap (f (h⁻¹ • y))
              refine LinearMap.congr_fun (TensorProduct.ext' fun v w => ?_) (f (h⁻¹ • y))
              exact congrArg (V.transport h.1 _ _ pxy v ⊗ₜ[ℂ] ·) (ekb.comm h (h⁻¹ • y) y py w) }
        rw [multiplicity_equiv b he1]
        have hmb : b.multiplicity (V.convAct H (b.rep.conjPush H k.1 (hnorm k))) =
            Module.finrank ℂ
              ↥(bundleHomSubmodule b.rep (V.convAct H (b.rep.conjPush H k.1 (hnorm k)))) :=
          congrArg (fun q : B => q.multiplicity _) (Quotient.out_eq b).symm
        rw [hmb, finrank_bundleHomSubmodule]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : a.1 • x = x
        · rw [if_pos hx, fiberTrace_convAct H V _ a x hx, Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => ?_
          have hcp : (b.rep.conjPush H k.1 (hnorm k)).fiberTrace a y =
              b.rep.fiberTrace ⟨k.1⁻¹ * a.1 * k.1, hnorm k a.1 a.2⟩ (k.1⁻¹ • y) := by
            unfold EquivBundle.fiberTrace
            have hiff : a • y = y ↔
                (⟨k.1⁻¹ * a.1 * k.1, hnorm k a.1 a.2⟩ : ↥H) • (k.1⁻¹ • y) = k.1⁻¹ • y := by
              change a.1 • y = y ↔ (k.1⁻¹ * a.1 * k.1) • (k.1⁻¹ • y) = k.1⁻¹ • y
              rw [mul_smul, mul_smul, smul_inv_smul, inv_smul_eq_iff, smul_inv_smul]
            by_cases hy : a • y = y
            · rw [dif_pos hy, dif_pos (hiff.mp hy)]; rfl
            · rw [dif_neg hy, dif_neg (mt hiff.mpr hy)]
          rw [hcp, mul_assoc]
        · rw [if_neg hx]
          have hna : a⁻¹ • x ≠ x := fun h => hx (by
            change a.1⁻¹ • x = x at h
            rw [inv_smul_eq_iff] at h; exact h.symm)
          unfold EquivBundle.fiberTrace
          rw [dif_neg hna, mul_zero]
      simp_rw [hmult_k, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hax : a.1 • x = x := (Finset.mem_filter.mp hx).2
      rw [Finset.sum_comm]
      calc
        ∑ y : X, ∑ b : B, V.fiberTrace a.1 (x, y) *
            (b.rep.fiberTrace ⟨k.1⁻¹ * a.1 * k.1, hnorm k a.1 a.2⟩ (k.1⁻¹ • y) *
              b.rep.fiberTrace a⁻¹ x)
          = ∑ y : X, V.fiberTrace a.1 (x, y) *
              ((Finset.univ.filter fun h : ↥H =>
                y = (k.1 * h.1⁻¹) • x ∧ a.1 * (k.1 * h.1⁻¹) = (k.1 * h.1⁻¹) * a.1).card : ℂ) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [← Finset.mul_sum, sum_irredBundle_fiberTrace]
            by_cases hy : a.1 • y = y
            · have hfix : (⟨k.1⁻¹ * a.1 * k.1, hnorm k a.1 a.2⟩ : ↥H) • (k.1⁻¹ • y) = k.1⁻¹ • y ∧
                  a • x = x := ⟨by
                change (k.1⁻¹ * a.1 * k.1) • (k.1⁻¹ • y) = k.1⁻¹ • y
                rw [mul_smul, mul_smul, smul_inv_smul, hy], hax⟩
              rw [if_pos hfix]
              congr 1
              have hiff_h : ∀ h : ↥H,
                  (h • (k.1⁻¹ • y) = x ∧ h * ⟨k.1⁻¹ * a.1 * k.1, hnorm k a.1 a.2⟩ * h⁻¹ = a) ↔
                  (y = (k.1 * h.1⁻¹) • x ∧ a.1 * (k.1 * h.1⁻¹) = (k.1 * h.1⁻¹) * a.1) :=
                fun h => by
                  have h1 : h • (k.1⁻¹ • y) = x ↔ y = (k.1 * h.1⁻¹) • x := by
                    change h.1 • (k.1⁻¹ • y) = x ↔ y = (k.1 * h.1⁻¹) • x
                    rw [mul_smul, ← inv_smul_eq_iff, ← inv_smul_eq_iff, inv_inv, eq_comm]
                  have h2 : h * ⟨k.1⁻¹ * a.1 * k.1, hnorm k a.1 a.2⟩ * h⁻¹ = a ↔
                      a.1 * (k.1 * h.1⁻¹) = (k.1 * h.1⁻¹) * a.1 := by
                    rw [Subtype.ext_iff]
                    change h.1 * (k.1⁻¹ * a.1 * k.1) * h.1⁻¹ = a.1 ↔ _
                    refine ⟨fun he => ?_, fun he => ?_⟩
                    · calc a.1 * (k.1 * h.1⁻¹)
                          = (k.1 * h.1⁻¹) * (h.1 * (k.1⁻¹ * a.1 * k.1) * h.1⁻¹) := by group
                        _ = (k.1 * h.1⁻¹) * a.1 := by rw [he]
                    · calc h.1 * (k.1⁻¹ * a.1 * k.1) * h.1⁻¹
                          = h.1 * k.1⁻¹ * (a.1 * (k.1 * h.1⁻¹)) := by group
                        _ = h.1 * k.1⁻¹ * ((k.1 * h.1⁻¹) * a.1) := by rw [he]
                        _ = a.1 := by group
                  exact and_congr h1 h2
              refine congrArg Nat.cast (congrArg Finset.card (Finset.ext fun h => ?_))
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact hiff_h h
            · have hv0 : V.fiberTrace a.1 (x, y) = 0 := by
                unfold EquivBundle.fiberTrace
                exact dif_neg fun hp => hy (Prod.mk.inj hp).2
              rw [hv0, zero_mul, zero_mul]
        _ = ∑ h : ↥H, if a.1 * (k.1 * h.1⁻¹) = (k.1 * h.1⁻¹) * a.1 then
              V.fiberTrace a.1 (x, (k.1 * h.1⁻¹) • x) else 0 := by
            simp_rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun h _ => ?_
            rw [Finset.sum_eq_single ((k.1 * h.1⁻¹) • x)]
            · by_cases hc : a.1 * (k.1 * h.1⁻¹) = (k.1 * h.1⁻¹) * a.1 <;> simp [hc]
            · intro y _ hy; simp [hy]
            · intro hm; exact False.elim (hm (Finset.mem_univ _))
    -- Sum over `k : ↥H'`: `z = k * h⁻¹` hits each `z ∈ H'` `|H|` times, cancelling `|H|⁻¹`.
    have htrP : LinearMap.trace ℂ ↥P actVP =
        (Fintype.card ↥H' : ℂ)⁻¹ *
          ∑ a : G, ∑ z : G,
            if a ∈ H ∧ z ∈ H' ∧ a * z = z * a then
              ∑ x : FixedPt X a, V.fiberTrace a (x.1, z • x.1)
            else 0 := by
      rw [htrP1]
      congr 1
      simp_rw [htr_k, ← Finset.mul_sum]
      have hreidx : ∀ (a : ↥H) (x : X),
          (∑ k : ↥H', ∑ h : ↥H,
            if a.1 * (k.1 * h.1⁻¹) = (k.1 * h.1⁻¹) * a.1 then
              V.fiberTrace a.1 (x, (k.1 * h.1⁻¹) • x) else 0) =
          (Fintype.card ↥H : ℂ) *
            ∑ z : ↥H', if a.1 * z.1 = z.1 * a.1 then V.fiberTrace a.1 (x, z.1 • x) else 0 :=
        fun a x => by
          rw [Finset.sum_comm]
          have hconst : ∀ h : ↥H,
              (∑ k : ↥H', if a.1 * (k.1 * h.1⁻¹) = (k.1 * h.1⁻¹) * a.1 then
                V.fiberTrace a.1 (x, (k.1 * h.1⁻¹) • x) else 0) =
              ∑ z : ↥H', if a.1 * z.1 = z.1 * a.1 then V.fiberTrace a.1 (x, z.1 • x) else 0 :=
            fun h => by
              let hH' : ↥H' := ⟨h.1, hpair.1 h.2⟩
              refine Finset.sum_bij (fun k _ => k * hH'⁻¹)
                (fun _ _ => Finset.mem_univ _)
                (fun k₁ _ k₂ _ he => mul_right_cancel he)
                (fun z _ => ⟨z * hH', Finset.mem_univ _, mul_inv_cancel_right z hH'⟩)
                (fun _ _ => rfl)
          simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hswap : (∑ k : ↥H', ∑ a : ↥H,
          ∑ x ∈ Finset.univ.filter (fun x : X => a.1 • x = x),
            ∑ h : ↥H, if a.1 * (k.1 * h.1⁻¹) = (k.1 * h.1⁻¹) * a.1 then
              V.fiberTrace a.1 (x, (k.1 * h.1⁻¹) • x) else 0) =
          (Fintype.card ↥H : ℂ) *
            ∑ a : ↥H, ∑ z : ↥H',
              if a.1 * z.1 = z.1 * a.1 then
                ∑ x : FixedPt X a.1, V.fiberTrace a.1 (x.1, z.1 • x.1) else 0 := by
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        simp_rw [hreidx a, ← Finset.mul_sum]
        congr 1
        have hfx : ∀ z : ↥H',
            (∑ x ∈ Finset.univ.filter (fun x : X => a.1 • x = x),
              if a.1 * z.1 = z.1 * a.1 then V.fiberTrace a.1 (x, z.1 • x) else 0) =
            if a.1 * z.1 = z.1 * a.1 then
              ∑ x : FixedPt X a.1, V.fiberTrace a.1 (x.1, z.1 • x.1) else 0 := fun z => by
          by_cases hc : a.1 * z.1 = z.1 * a.1
          · simp only [if_pos hc]
            exact Finset.sum_bij (fun x hx => (⟨x, (Finset.mem_filter.mp hx).2⟩ : FixedPt X a.1))
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun x _ => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, rfl⟩)
              (fun _ _ => rfl)
          · simp [hc]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun z _ => hfx z
      rw [hswap, ← mul_assoc, inv_mul_cancel₀ hH0, one_mul]
      have hliftA : ∀ a : G,
          (∑ z : G, if a ∈ H ∧ z ∈ H' ∧ a * z = z * a then
            ∑ x : FixedPt X a, V.fiberTrace a (x.1, z • x.1) else 0) =
          if ha : a ∈ H then
            ∑ z : ↥H', if a * z.1 = z.1 * a then
              ∑ x : FixedPt X a, V.fiberTrace a (x.1, z.1 • x.1) else 0
          else 0 := fun a => by
        by_cases ha : a ∈ H
        · rw [dif_pos ha]
          let gZ : G → ℂ := fun z => if a ∈ H ∧ z ∈ H' ∧ a * z = z * a then
            ∑ x : FixedPt X a, V.fiberTrace a (x.1, z • x.1) else 0
          have hgZ : (∑ z : G, gZ z) =
              ∑ z ∈ Finset.univ.filter (fun z : G => z ∈ H'), gZ z := by
            rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun z _ => by
              by_cases hz : z ∈ H'
              · rw [if_pos hz]
              · rw [if_neg hz]; exact if_neg fun h => hz h.2.1
          change (∑ z : G, gZ z) = _; rw [hgZ]; symm
          exact Finset.sum_bij (fun (z : ↥H') _ => z.1)
            (fun z _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun z hz => ⟨⟨z, (Finset.mem_filter.mp hz).2⟩, Finset.mem_univ _, rfl⟩)
            (fun z _ => by
              dsimp only [gZ]
              by_cases hc : a * z.1 = z.1 * a
              · rw [if_pos hc, if_pos ⟨ha, z.2, hc⟩]
              · rw [if_neg hc, if_neg fun h => hc h.2.2])
        · rw [dif_neg ha]
          exact Finset.sum_eq_zero fun z _ => if_neg fun h => ha h.1
      simp_rw [hliftA]
      let gA : G → ℂ := fun a =>
        if ha : a ∈ H then ∑ z : ↥H', if a * z.1 = z.1 * a then
          ∑ x : FixedPt X a, V.fiberTrace a (x.1, z.1 • x.1) else 0 else 0
      have hgA : (∑ a : G, gA a) = ∑ a ∈ Finset.univ.filter (fun a : G => a ∈ H), gA a := by
        rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun a _ => by
          by_cases ha : a ∈ H
          · rw [if_pos ha]
          · rw [if_neg ha]; exact dif_neg ha
      change _ = ∑ a : G, gA a; rw [hgA]
      exact Finset.sum_bij (fun (a : ↥H) _ => a.1)
        (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ a.1, a.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun a ha => ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩)
        (fun a _ => by simp only [gA, dif_pos a.2])
    exact htrP.trans (by convert (trace_lusztigNewModule_closedForm G X H H' hpair V).symm)
  -- Step 5: Transport the positive orbit-sum basis `bP` across the `KGAlgebra G X`-isomorphism
  -- `P ≅ E_{H, H'}(X)`!
  have : Module.Finite ℂ ↥P := Module.Finite.of_basis bP
  have hIso := @kgModule_equiv_of_trace_eq G X _ _ _ _
    ↥P _ _ _ modP towP (LusztigNewModule G X H H' hpair) _ _ _ _ _ htr_eq
  rcases hIso with ⟨eIso, heIso⟩
  let eFin : Orb ≃ Fin (Fintype.card Orb) := Fintype.equivFin Orb
  let bFin : Module.Basis (Fin (Fintype.card Orb)) ℂ (LusztigNewModule G X H H' hpair) :=
    (bP.map eIso).reindex eFin
  refine ⟨Fintype.card Orb, bFin, fun t ht i j => ?_⟩
  rcases ht with ⟨V, _, rfl⟩
  rcases hbP_pos V (eFin.symm i) (eFin.symm j) with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  have hbj : bFin j = eIso (bP (eFin.symm j)) := by simp [bFin]
  have hact_eq : KGAlgebra.classOf V • bFin j =
      eIso (@SMul.smul _ _ modP.toSMul (KGAlgebra.classOf V) (bP (eFin.symm j))) := by
    rw [hbj]; exact (heIso (KGAlgebra.classOf V) _).symm
  rw [hact_eq]; simpa [bFin] using hm

/-- **Main Corollary (`ℝ_{≥ 0}`-Positivity for All Finite Groups and All Normal Subgroup Pairs).**
For every finite group `G`, finite `G`-set `X`, and normal subgroup pair `H ⊴ H' ≤ G`, Lusztig's new
module `E_{H, H'}(X)` is positive in the exact sense of G. Lusztig, arXiv:2510.21499, Sections 0.2
and 7.2 (and in fact every equivariant bundle class `1 ⊗ [V]`, not only irreducible ones, has
`ℕ`-entries in the same basis). -/
theorem lusztigNewModule_positive (G X : Type) [Group G] [Fintype G] [Fintype X] [MulAction G X]
    (H H' : Subgroup G) (hpair : IsNormalPair H H') :
    IsPositiveModule (KGAlgebra G X) (canonicalBasisSet G X)
      (LusztigNewModule G X H H' hpair) :=
  (lusztigNewModule_integrallyPositive G X H H' hpair).isPositiveModule

/-- Exact dimension of `E_{H, H'}(X)` via the `(H'/H)`-orbit count on `B_H(X)`:
`dim_ℂ E_{H, H'}(X) = |B_H(X) / (H'/H)|` and
`|H'| * dim_ℂ E_{H, H'}(X) = #{(a, z, x) ∈ H × H' × X | a z = z a ∧ a • x = x ∧ z • x = x}`. -/
theorem card_mul_finrank_lusztigNewModule (G X : Type) [Group G] [Fintype G] [Fintype X]
    [MulAction G X] [DecidableEq G] [DecidableEq X] (H H' : Subgroup G) [Fintype ↥H']
    [DecidablePred (· ∈ H)] [DecidablePred (· ∈ H')] (hpair : IsNormalPair H H') :
    Fintype.card ↥H' * Module.finrank ℂ (LusztigNewModule G X H H' hpair) =
      (Finset.univ.filter fun t : (G × G) × X =>
        t.1.1 ∈ H ∧ t.1.2 ∈ H' ∧ t.1.1 * t.1.2 = t.1.2 * t.1.1 ∧
          t.1.1 • t.2 = t.2 ∧ t.1.2 • t.2 = t.2).card := by
  classical
  have hH'0 : (Fintype.card ↥H' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  -- Evaluate the trace identity on the unit bundle `V = diagonal G X`!
  have hone : KGAlgebra.classOf (EquivBundle.diagonal G X) = (1 : KGAlgebra G X) := rfl
  have hLHS : LinearMap.trace ℂ (LusztigNewModule G X H H' hpair)
      (DistribSMul.toLinearMap ℂ (LusztigNewModule G X H H' hpair)
        (KGAlgebra.classOf (EquivBundle.diagonal G X))) =
      (Module.finrank ℂ (LusztigNewModule G X H H' hpair) : ℂ) := by
    have hid : DistribSMul.toLinearMap ℂ (LusztigNewModule G X H H' hpair)
        (KGAlgebra.classOf (EquivBundle.diagonal G X)) = LinearMap.id := by
      ext f; rw [hone]; exact one_smul _ f
    rw [hid, LinearMap.trace_id]
  have hcf := trace_lusztigNewModule_closedForm G X H H' hpair (EquivBundle.diagonal G X)
  have hRHS : (Fintype.card ↥H' : ℂ)⁻¹ *
      (∑ a : G, ∑ z : G, if a ∈ H ∧ z ∈ H' ∧ a * z = z * a then
        ∑ x : FixedPt X a, (EquivBundle.diagonal G X).fiberTrace a (x.1, z • x.1) else 0) =
      (Fintype.card ↥H' : ℂ)⁻¹ *
        ((Finset.univ.filter fun t : (G × G) × X =>
          t.1.1 ∈ H ∧ t.1.2 ∈ H' ∧ t.1.1 * t.1.2 = t.1.2 * t.1.1 ∧
            t.1.1 • t.2 = t.2 ∧ t.1.2 • t.2 = t.2).card : ℂ) := by
    congr 1
    rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun z _ => ?_
    by_cases h : a ∈ H ∧ z ∈ H' ∧ a * z = z * a
    · rw [if_pos h]
      have hd : ∀ x : FixedPt X a, (EquivBundle.diagonal G X).fiberTrace a (x.1, z • x.1) =
          if z • x.1 = x.1 then 1 else 0 := fun x => by
        let zx : FixedPt X a := ⟨z • x.1, by rw [← mul_smul, h.2.2, mul_smul, x.2]⟩
        refine (fiberTrace_diagonal (G := G) (X := X) a x zx).trans ?_
        by_cases hz : z • x.1 = x.1
        · rw [if_pos hz.symm, if_pos hz]
        · rw [if_neg (Ne.symm hz), if_neg hz]
      simp_rw [hd]
      let gX : X → ℂ := fun x => if z • x = x then 1 else 0
      have hgX : (∑ x ∈ Finset.univ.filter (fun x : X => a • x = x), gX x) =
          ∑ x : X, ↑(if a ∈ H ∧ z ∈ H' ∧ a * z = z * a ∧ a • x = x ∧ z • x = x
            then (1 : ℕ) else 0) := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun x _ => ?_
        simp only [gX, h.1, h.2.1, h.2.2, true_and]
        by_cases ha : a • x = x <;> by_cases hz : z • x = x <;> simp [ha, hz]
      rw [← hgX]
      exact Finset.sum_bij (fun (x : FixedPt X a) _ => x.1)
        (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
        (fun _ _ _ _ he => Subtype.ext he)
        (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    · rw [if_neg h]
      refine (Finset.sum_eq_zero fun x _ => ?_).symm
      have hf : ¬(a ∈ H ∧ z ∈ H' ∧ a * z = z * a ∧ a • x = x ∧ z • x = x) :=
        fun ht => h ⟨ht.1, ht.2.1, ht.2.2.1⟩
      simp [hf]
  have hcf' : LinearMap.trace ℂ (LusztigNewModule G X H H' hpair)
      (DistribSMul.toLinearMap ℂ (LusztigNewModule G X H H' hpair)
        (KGAlgebra.classOf (EquivBundle.diagonal G X))) =
      (Fintype.card ↥H' : ℂ)⁻¹ *
        (∑ a : G, ∑ z : G, if a ∈ H ∧ z ∈ H' ∧ a * z = z * a then
          ∑ x : FixedPt X a, (EquivBundle.diagonal G X).fiberTrace a (x.1, z • x.1) else 0) := by
    convert hcf
  have hfeq := hLHS.symm.trans (hcf'.trans hRHS)
  have hmul : (Fintype.card ↥H' : ℂ) *
      (Module.finrank ℂ (LusztigNewModule G X H H' hpair) : ℂ) =
      ((Finset.univ.filter fun t : (G × G) × X =>
        t.1.1 ∈ H ∧ t.1.2 ∈ H' ∧ t.1.1 * t.1.2 = t.1.2 * t.1.1 ∧
          t.1.1 • t.2 = t.2 ∧ t.1.2 • t.2 = t.2).card : ℂ) := by
    rw [hfeq, ← mul_assoc, mul_inv_cancel₀ hH'0, one_mul]
  exact_mod_cast hmul

/-- Every subgroup pair `(⊥, H')` (trivial subgroup inside any `H' ≤ G`) is normal. -/
theorem isNormalPair_bot {G : Type*} [Group G] (H' : Subgroup G) :
    IsNormalPair (⊥ : Subgroup G) H' :=
  ⟨bot_le, fun h hh g _ => by
    rw [Subgroup.mem_bot.mp hh, mul_one, mul_inv_cancel]; exact Subgroup.one_mem ⊥⟩

/-- Every diagonal subgroup pair `(H, H)` (`H ≤ G`) is normal. -/
theorem isNormalPair_self {G : Type*} [Group G] (H : Subgroup G) :
    IsNormalPair H H :=
  ⟨le_rfl, fun _ hh _ hg => H.mul_mem (H.mul_mem hg hh) (H.inv_mem hg)⟩

/-- Every normal subgroup `N ⊴ G` gives a normal subgroup pair `(N, ⊤)`. -/
theorem isNormalPair_top {G : Type*} [Group G] (N : Subgroup G) [hN : N.Normal] :
    IsNormalPair N (⊤ : Subgroup G) :=
  ⟨le_top, fun h hh g _ => hN.conj_mem h hh g⟩

/-- Every subgroup inclusion `M ≤ P` in an abelian group `G` is a normal subgroup pair. -/
theorem isNormalPair_of_le_comm {G : Type*} [CommGroup G] {M P : Subgroup G} (hMP : M ≤ P) :
    IsNormalPair M P :=
  ⟨hMP, fun h hh g _ => by rwa [mul_comm g h, mul_assoc, mul_inv_cancel, mul_one]⟩

/-- **Recovery of G. Lusztig, Adv. Math. 327 (2018), Theorem 4.2 (Special Module `(1, G)`).**
For every finite group `G` and finite `G`-set `X`, the special pair `(⊥, ⊤)` gives the unique simple
module `V_{(1, 1)}` (multiplicity `1` when `c.rep = 1` and `ρ` is the trivial representation of
`Z_G(1)`, and `0` on every other pair in `M(G)`), which is integrally positive (hence positive) and
has `ℂ`-dimension equal to the number of `G`-orbits `|G \ X|`. -/
theorem special_pair_integrallyPositive (G X : Type) [Group G] [Fintype G] [Fintype X]
    [MulAction G X] :
    IsIntegrallyPositiveModule (KGAlgebra G X) (canonicalBasisSet G X)
      (LusztigNewModule G X ⊥ ⊤ (isNormalPair_bot ⊤)) ∧
    IsPositiveModule (KGAlgebra G X) (canonicalBasisSet G X)
      (LusztigNewModule G X ⊥ ⊤ (isNormalPair_bot ⊤)) ∧
    (∀ p : LusztigPair G,
      let cond := p.1.rep = 1 ∧
        Nonempty (ComplexRepEquiv p.2.rep (ComplexRep.trivial ↥(Centralizer G p.1.rep)))
      (cond → lusztigMultiplicity G ⊥ ⊤ (isNormalPair_bot ⊤) p = 1) ∧
      (¬cond → lusztigMultiplicity G ⊥ ⊤ (isNormalPair_bot ⊤) p = 0)) := by
  classical
  refine ⟨lusztigNewModule_integrallyPositive G X ⊥ ⊤ (isNormalPair_bot ⊤),
    lusztigNewModule_positive G X ⊥ ⊤ (isNormalPair_bot ⊤), fun ⟨c, ρ⟩ => ?_⟩
  let p : LusztigPair G := ⟨c, ρ⟩
  let S := lusztigCosetImageRep G ⊥ ⊤ (isNormalPair_bot ⊤) p.1.rep
  have hcard_top : Fintype.card ↥(⊤ : Subgroup G) = Fintype.card G :=
    Fintype.card_congr Subgroup.topEquiv.toEquiv
  have hmult : (lusztigMultiplicity G ⊥ ⊤ (isNormalPair_bot ⊤) p : ℂ) =
      (Fintype.card ↥(Centralizer G p.1.rep) : ℂ)⁻¹ *
        ∑ z : ↥(Centralizer G p.1.rep), S.character z * p.2.character z⁻¹ := by
    have hm : lusztigMultiplicity G ⊥ ⊤ (isNormalPair_bot ⊤) p =
        Module.finrank ℂ ↥(intertwinerSubmodule p.2.rep S) := by
      unfold lusztigMultiplicity
      conv_lhs => rw [← Quotient.out_eq p.2]
      rfl
    have hc : ∀ z : ↥(Centralizer G c.rep), ρ.rep.character z⁻¹ = ρ.character z⁻¹ := fun z =>
      congrArg (fun q : IrredRep ↥(Centralizer G c.rep) => q.character z⁻¹) (Quotient.out_eq ρ)
    rw [hm, finrank_intertwinerSubmodule]
    exact congrArg _ (Finset.sum_congr rfl fun z _ => congrArg (S.character z * ·) (hc z))
  by_cases ha : p.1.rep = 1
  · have hS1 : ∀ z : ↥(Centralizer G p.1.rep), S.character z = 1 := fun z => by
      rw [lusztigCosetImageRep_character, hcard_top]
      have hf : (Finset.univ.filter fun u : G =>
          u⁻¹ * p.1.rep * u ∈ (⊥ : Subgroup G) ∧ u⁻¹ * z.1 * u ∈ (⊤ : Subgroup G)) =
          Finset.univ := Finset.filter_true_of_mem fun u _ => by
        simp [ha]
      rw [hf, Finset.card_univ, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    let triv := ComplexRep.trivial ↥(Centralizer G p.1.rep)
    have htriv_irr : triv.IsIrreducible := by
      refine ⟨(inferInstance : Nontrivial ℂ), fun U _ => ?_⟩
      by_cases h0 : U = ⊥
      · exact Or.inl h0
      · refine Or.inr (Submodule.eq_top_iff'.mpr fun (c : ℂ) => ?_)
        obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
        let u₀ : ℂ := u
        have hu0' : u₀ ≠ 0 := hu0
        have hmem : (c * u₀⁻¹) • u ∈ U := U.smul_mem (c * u₀⁻¹) hu
        have heq : (c * u₀⁻¹) • u = c := by
          change (c * u₀⁻¹) * u₀ = c; rw [mul_assoc, inv_mul_cancel₀ hu0', mul_one]
        rwa [heq] at hmem
    have htriv_ch : ∀ z : ↥(Centralizer G p.1.rep), triv.character z = 1 := fun z => by
      change LinearMap.trace ℂ ℂ LinearMap.id = 1
      rw [LinearMap.trace_id, Module.finrank_self, Nat.cast_one]
    let ρ₀ : IrredRep ↥(Centralizer G p.1.rep) :=
      Quotient.mk (irredRepSetoid _) ⟨triv, htriv_irr⟩
    simp_rw [hS1] at hmult
    have h1 : ∀ z : ↥(Centralizer G p.1.rep), (1 : ℂ) * p.2.character z⁻¹ =
        ρ₀.character z * p.2.character z⁻¹ := fun z => by
      change 1 * _ = triv.character z * _; rw [htriv_ch]
    simp_rw [h1] at hmult
    have horth : (Fintype.card ↥(Centralizer G p.1.rep) : ℂ)⁻¹ *
        ∑ g : ↥(Centralizer G p.1.rep), ρ₀.character g * p.2.character g⁻¹ =
        if ρ₀ = p.2 then 1 else 0 :=
      (irredRep_first_orthogonality p.2 ρ₀).trans (if_congr eq_comm rfl rfl)
    have hnp : IsNormalPair (⊥ : Subgroup G) ⊤ := ⟨bot_le, fun h hh g _ => by
      rw [Subgroup.mem_bot.mp hh, mul_one, mul_inv_cancel]; exact (⊥ : Subgroup G).one_mem⟩
    have hmult' : (lusztigMultiplicity G ⊥ ⊤ hnp p : ℂ) =
        if ρ₀ = p.2 then 1 else 0 := hmult.trans horth
    have hiff : ρ₀ = ρ ↔ Nonempty (ComplexRepEquiv ρ.rep triv) := by
      refine ⟨fun h => ?_, fun ⟨e⟩ => ?_⟩
      · rcases Quotient.exact (h.trans (Quotient.out_eq ρ).symm) with ⟨e⟩; exact ⟨e.symm⟩
      · exact (@Quotient.sound _ (irredRepSetoid _) _ _ ⟨e.symm⟩).trans (Quotient.out_eq ρ)
    exact ⟨fun ⟨_, htr⟩ => by rw [if_pos (hiff.mpr htr)] at hmult'; exact_mod_cast hmult',
      fun hn => by rw [if_neg (fun h => hn ⟨ha, hiff.mp h⟩)] at hmult'; exact_mod_cast hmult'⟩
  · have hS0 : ∀ z : ↥(Centralizer G p.1.rep), S.character z = 0 := fun z => by
      rw [lusztigCosetImageRep_character]
      have hf : (Finset.univ.filter fun u : G =>
          u⁻¹ * p.1.rep * u ∈ (⊥ : Subgroup G) ∧ u⁻¹ * z.1 * u ∈ (⊤ : Subgroup G)) = ∅ :=
        Finset.filter_false_of_mem fun u _ h => ha <| by
          have h1 : u⁻¹ * p.1.rep * u = 1 := Subgroup.mem_bot.mp h.1
          have h2 : u * (u⁻¹ * p.1.rep * u) * u⁻¹ = u * 1 * u⁻¹ := by rw [h1]
          have hL : u * (u⁻¹ * p.1.rep * u) * u⁻¹ = p.1.rep := by group
          have hR : u * 1 * u⁻¹ = 1 := by group
          exact hL.symm.trans (h2.trans hR)
      rw [hf, Finset.card_empty, Nat.cast_zero, mul_zero]
    simp_rw [hS0, zero_mul, Finset.sum_const_zero, mul_zero] at hmult
    exact ⟨fun h => False.elim (ha h.1), fun _ => by exact_mod_cast hmult⟩

/-- **Recovery of Constructible Modules `(H, H)` (`H ≤ G`).**
For every finite group `G`, finite `G`-set `X`, and subgroup `H ≤ G`, the constructible module
`E_{H, H}(X)` (corresponding to `ℂ ⊗_ℤ K_H(X)` with canonical basis `B_H(X)`) is integrally positive
and positive. -/
theorem constructible_pair_integrallyPositive (G X : Type) [Group G] [Fintype G] [Fintype X]
    [MulAction G X] (H : Subgroup G) :
    IsIntegrallyPositiveModule (KGAlgebra G X) (canonicalBasisSet G X)
      (LusztigNewModule G X H H (isNormalPair_self H)) ∧
    IsPositiveModule (KGAlgebra G X) (canonicalBasisSet G X)
      (LusztigNewModule G X H H (isNormalPair_self H)) :=
  ⟨lusztigNewModule_integrallyPositive G X H H (isNormalPair_self H),
    lusztigNewModule_positive G X H H (isNormalPair_self H)⟩

/-- **Recovery and Generalization of G. Lusztig, arXiv:2510.21499v2, Sections 0.2, 4.7, 6.3, 6.4.**
For EVERY finite abelian group `G`, EVERY finite `G`-set `X`, and EVERY subgroup pair `M ≤ P ≤ G`:
1. `E_{M, P}(X)` is integrally positive (`ℕ`-entries, strengthening `ℝ_{≥ 0}`) and positive;
2. Every irreducible representation `ρ` of `Z_G(a) = G` has degree `1`, and the multiplicity of
   `V_{a, ρ}` in `E_{M, P}(X)` equals `1` if `a ∈ M` and `ρ|_P = 1`, and `0` otherwise (matching
   Lusztig's exact indexing set `{(e, ε) ∈ M × P^⊥}` in arXiv:2510.21499v2, Section 6.3);
3. `|P| * dim_ℂ E_{M, P}(X) = ∑_{x ∈ X} |M ∩ G_x| * |P ∩ G_x|`, matching Lusztig's exact orbit
   dimension formula `dim E_{M, P}(X) = ∑_A |X̄_A| · |M ∩ A| · |G| / |P + A|` in Section 6.4. -/
theorem abelian_lusztigMultiplicity_and_positivity (G X : Type) [CommGroup G] [Fintype G]
    [Fintype X] [MulAction G X] [DecidableEq X]
    (M P : Subgroup G) [Fintype ↥P] [DecidablePred (· ∈ M)] [DecidablePred (· ∈ P)]
    (hMP : M ≤ P) :
    IsIntegrallyPositiveModule (KGAlgebra G X) (canonicalBasisSet G X)
      (LusztigNewModule G X M P (isNormalPair_of_le_comm hMP)) ∧
    IsPositiveModule (KGAlgebra G X) (canonicalBasisSet G X)
      (LusztigNewModule G X M P (isNormalPair_of_le_comm hMP)) ∧
    (∀ p : LusztigPair G,
      let cond := p.1.rep ∈ M ∧
        ∀ z : ↥(Centralizer G p.1.rep), z.1 ∈ P → p.2.rep.rho z = LinearMap.id
      p.2.degree = 1 ∧
      (cond → lusztigMultiplicity G M P (isNormalPair_of_le_comm hMP) p = 1) ∧
      (¬cond → lusztigMultiplicity G M P (isNormalPair_of_le_comm hMP) p = 0)) ∧
    Fintype.card ↥P *
      Module.finrank ℂ (LusztigNewModule G X M P (isNormalPair_of_le_comm hMP)) =
      ∑ x : X, (Finset.univ.filter fun a : G => a ∈ M ∧ a • x = x).card *
        (Finset.univ.filter fun z : G => z ∈ P ∧ z • x = x).card := by
  classical
  have hpair := isNormalPair_of_le_comm hMP
  refine ⟨lusztigNewModule_integrallyPositive G X M P hpair,
    lusztigNewModule_positive G X M P hpair, fun p => ?_, ?_⟩
  · -- Degree 1 via Schur's lemma (every `ρ(z)` commutes with `Z_G(a)` since `G` is abelian).
    let Z := Centralizer G p.1.rep
    have hZ_all : ∀ g : G, g ∈ Z := fun g => mem_centralizer_elem.mpr (mul_comm _ _)
    have hirr : p.2.rep.IsIrreducible := (Quotient.out p.2).2
    have hscalar : ∀ z : ↥Z, ∃ c : ℂ, p.2.rep.rho z = c • LinearMap.id := fun z =>
      schur_scalar hirr (p.2.rep.rho z) fun k => by
        have hzk : z * k = k * z := Subtype.ext (mul_comm z.1 k.1)
        change p.2.rep.rho z * p.2.rep.rho k = p.2.rep.rho k * p.2.rep.rho z
        rw [← map_mul, ← map_mul, hzk]
    have hdeg : p.2.degree = 1 := by
      have hd_eq : p.2.degree = Module.finrank ℂ p.2.rep.space :=
        congrArg (fun q : IrredRep ↥Z => q.degree) (Quotient.out_eq p.2).symm
      rw [hd_eq]
      obtain ⟨v, hv⟩ : ∃ v : p.2.rep.space, v ≠ 0 := @exists_ne _ hirr.1 0
      let U := Submodule.span ℂ ({v} : Set p.2.rep.space)
      have hU_inv : ∀ z : ↥Z, ∀ u ∈ U, p.2.rep.rho z u ∈ U := fun z u hu => by
        rcases hscalar z with ⟨c, hc⟩
        rw [hc, LinearMap.smul_apply, LinearMap.id_apply]
        exact U.smul_mem c hu
      have hU_top : U = ⊤ := (hirr.2 U hU_inv).resolve_left fun hbot => hv <| by
        have hm : v ∈ U := Submodule.subset_span rfl
        rwa [hbot, Submodule.mem_bot] at hm
      have h1 : Module.finrank ℂ ↥U = 1 := finrank_span_singleton hv
      rw [hU_top, finrank_top] at h1
      exact h1
    refine ⟨hdeg, ?_⟩
    -- Compute `lusztigMultiplicity` via `lusztigCosetImageRep_character`.
    have hd_sp : (Module.finrank ℂ p.2.rep.space : ℂ) = 1 := by
      have hd_eq : p.2.degree = Module.finrank ℂ p.2.rep.space :=
        congrArg (fun q : IrredRep ↥Z => q.degree) (Quotient.out_eq p.2).symm
      rw [← hd_eq, hdeg, Nat.cast_one]
    have hch_eq : ∀ z : ↥Z, p.2.character z = p.2.rep.character z := fun z =>
      congrArg (fun q : IrredRep ↥Z => q.character z) (Quotient.out_eq p.2).symm
    let S := lusztigCosetImageRep G M P hpair p.1.rep
    have hm_c : (lusztigMultiplicity G M P hpair p : ℂ) =
        (Fintype.card ↥Z : ℂ)⁻¹ *
          ∑ z : ↥Z, S.character z * p.2.character z⁻¹ := by
      have hm : lusztigMultiplicity G M P hpair p =
          Module.finrank ℂ ↥(intertwinerSubmodule p.2.rep S) :=
        congrArg (fun q : IrredRep ↥Z => q.multiplicity S) (Quotient.out_eq p.2).symm
      rw [hm, finrank_intertwinerSubmodule]
      exact congrArg _ (Finset.sum_congr rfl fun z _ => congrArg _ (hch_eq z⁻¹).symm)
    have hZ_card : Fintype.card ↥Z = Fintype.card G :=
      Fintype.card_of_bijective (f := fun z : ↥Z => z.1)
        ⟨fun _ _ h => Subtype.ext h, fun g => ⟨⟨g, hZ_all g⟩, rfl⟩⟩
    have hG0 : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hP0 : (Fintype.card ↥P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hS_ch : ∀ z : ↥Z, S.character z =
        if p.1.rep ∈ M ∧ z.1 ∈ P then
          (Fintype.card ↥P : ℂ)⁻¹ * (Fintype.card G : ℂ)
        else 0 := fun z => by
      rw [lusztigCosetImageRep_character]
      have hconj : ∀ u : G, u⁻¹ * p.1.rep * u = p.1.rep ∧ u⁻¹ * z.1 * u = z.1 := fun u =>
        ⟨by rw [mul_comm u⁻¹, mul_assoc, inv_mul_cancel, mul_one],
         by rw [mul_comm u⁻¹, mul_assoc, inv_mul_cancel, mul_one]⟩
      simp_rw [(hconj _).1, (hconj _).2]
      by_cases h : p.1.rep ∈ M ∧ z.1 ∈ P
      · simp [h]
      · simp [h]
    by_cases ha : p.1.rep ∈ M
    · have havg : (lusztigMultiplicity G M P hpair p : ℂ) =
          (Fintype.card ↥P : ℂ)⁻¹ * ∑ k : ↥P, p.2.rep.character ⟨k.1, hZ_all k.1⟩⁻¹ := by
        rw [hm_c, hZ_card]
        simp_rw [hS_ch, hch_eq]
        have hsimpl : ∀ z : ↥Z,
            (if p.1.rep ∈ M ∧ z.1 ∈ P then
              (Fintype.card ↥P : ℂ)⁻¹ * (Fintype.card G : ℂ) else 0) *
              p.2.rep.character z⁻¹ =
            (Fintype.card G : ℂ) * ((Fintype.card ↥P : ℂ)⁻¹ *
              if z.1 ∈ P then p.2.rep.character z⁻¹ else 0) := fun z => by
          by_cases hz : z.1 ∈ P <;> simp [ha, hz, mul_comm, mul_assoc]
        simp_rw [hsimpl, ← Finset.mul_sum]
        rw [← mul_assoc, inv_mul_cancel₀ hG0, one_mul]
        congr 1
        symm
        let gP : ↥Z → ℂ := fun z => p.2.rep.character z⁻¹
        have hgf : (∑ z ∈ Finset.univ.filter (fun z : ↥Z => z.1 ∈ P), gP z) =
            ∑ z : ↥Z, if z.1 ∈ P then gP z else 0 := Finset.sum_filter _ gP
        rw [← hgf]
        exact Finset.sum_bij (fun (k : ↥P) _ => (⟨k.1, hZ_all k.1⟩ : ↥Z))
          (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
          (fun _ _ _ _ h => Subtype.ext (congrArg (fun z : ↥Z => z.1) h))
          (fun z hz => ⟨⟨z.1, (Finset.mem_filter.mp hz).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
          (fun _ _ => rfl)
      by_cases htriv : ∀ z : ↥Z, z.1 ∈ P → p.2.rep.rho z = LinearMap.id
      · have hch1 : ∀ k : ↥P, p.2.rep.character ⟨k.1, hZ_all k.1⟩⁻¹ = 1 := fun k => by
          change LinearMap.trace ℂ p.2.rep.space (p.2.rep.rho ⟨k.1⁻¹, hZ_all k.1⁻¹⟩) = 1
          rw [htriv _ (P.inv_mem k.2), LinearMap.trace_id, hd_sp]
        simp_rw [hch1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
          inv_mul_cancel₀ hP0] at havg
        exact ⟨fun _ => by exact_mod_cast havg, fun hn => False.elim (hn ⟨ha, htriv⟩)⟩
      · refine ⟨fun h => False.elim (htriv h.2), fun _ => ?_⟩
        have hex : ∃ k₀ : ↥P, p.2.rep.rho ⟨k₀.1, hZ_all k₀.1⟩ ≠ LinearMap.id := by
          by_contra hall
          exact htriv fun z hz => by
            by_contra hne
            exact hall ⟨⟨z.1, hz⟩, hne⟩
        rcases hex with ⟨k₀, hk₀⟩
        rcases hscalar ⟨k₀.1, hZ_all k₀.1⟩⁻¹ with ⟨c₀, hc₀⟩
        have hc₀_ne : c₀ ≠ 1 := fun hc1 => hk₀ <| by
          rw [hc1, one_smul] at hc₀
          have hmul : p.2.rep.rho ⟨k₀.1, hZ_all k₀.1⟩ =
              p.2.rep.rho ⟨k₀.1, hZ_all k₀.1⟩ * p.2.rep.rho ⟨k₀.1, hZ_all k₀.1⟩⁻¹ := by
            rw [hc₀]; rfl
          rw [hmul, ← map_mul, mul_inv_cancel, map_one]; rfl
        let sumP : ℂ := ∑ k : ↥P, p.2.rep.character ⟨k.1, hZ_all k.1⟩⁻¹
        have hshift : c₀ * sumP = sumP := by
          have hmul_ch : ∀ k : ↥P,
              p.2.rep.character ⟨(k₀ * k).1, hZ_all (k₀ * k).1⟩⁻¹ =
                c₀ * p.2.rep.character ⟨k.1, hZ_all k.1⟩⁻¹ := fun k => by
            have heq : (⟨(k₀ * k).1, hZ_all (k₀ * k).1⟩ : ↥Z)⁻¹ =
                ⟨k₀.1, hZ_all k₀.1⟩⁻¹ * ⟨k.1, hZ_all k.1⟩⁻¹ :=
              Subtype.ext (by change (k₀.1 * k.1)⁻¹ = k₀.1⁻¹ * k.1⁻¹; rw [mul_inv_rev, mul_comm])
            change LinearMap.trace ℂ _ (p.2.rep.rho _) = _
            rw [heq, map_mul, hc₀]
            change LinearMap.trace ℂ _ ((c₀ • LinearMap.id).comp (p.2.rep.rho _)) = _
            rw [LinearMap.smul_comp, LinearMap.id_comp, map_smul, smul_eq_mul]; rfl
          symm
          refine (Equiv.sum_comp (Equiv.mulLeft k₀)
            (fun k : ↥P => p.2.rep.character ⟨k.1, hZ_all k.1⟩⁻¹)).symm.trans ?_
          exact (Finset.sum_congr rfl fun k _ => hmul_ch k).trans (Finset.mul_sum _ _ _).symm
        have hs0 : sumP = 0 := by
          have : (c₀ - 1) * sumP = 0 := by rw [sub_mul, hshift, one_mul, sub_self]
          exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hc₀_ne)
        change (lusztigMultiplicity G M P hpair p : ℂ) = (Fintype.card ↥P : ℂ)⁻¹ * sumP at havg
        rw [hs0, mul_zero] at havg
        exact_mod_cast havg
    · have h0 : ∀ z : ↥Z, S.character z * p.2.character z⁻¹ = 0 := fun z => by
        rw [hS_ch, if_neg (fun h => ha h.1), zero_mul]
      simp_rw [h0, Finset.sum_const_zero, mul_zero] at hm_c
      exact ⟨fun h => False.elim (ha h.1), fun _ => by exact_mod_cast hm_c⟩
  · -- Exact dimension formula matching arXiv:2510.21499v2, Section 6.4.
    rw [card_mul_finrank_lusztigNewModule]
    simp_rw [Finset.card_filter]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hc : a * z = z * a := mul_comm a z
    by_cases ha : a ∈ M ∧ a • x = x <;> by_cases hz : z ∈ P ∧ z • x = x
    · rw [if_pos ha, if_pos hz, if_pos ⟨ha.1, hz.1, hc, ha.2, hz.2⟩, mul_one]
    · rw [if_pos ha, if_neg hz, if_neg (fun h => hz ⟨h.2.1, h.2.2.2.2⟩), mul_zero]
    · rw [if_neg ha, if_pos hz, if_neg (fun h => ha ⟨h.1, h.2.2.2.1⟩), zero_mul]
    · rw [if_neg ha, if_neg hz, if_neg (fun h => ha ⟨h.1, h.2.2.2.1⟩), zero_mul]

/-- **Special Case `G = (ℤ/2ℤ)^d` (Exact Classical-Type Recovery of G. Lusztig,
arXiv:2510.21499v2, Sections 0.2, 4.7, 6.3, 7.5).**
For every rank `d : ℕ`, every finite `(ℤ/2ℤ)^d`-set `X`, and every pair of `𝔽_2`-subspaces
`M ≤ P ≤ (ℤ/2ℤ)^d` (in particular for `P = M^⊥` under a nondegenerate symplectic form when `M` is
isotropic, as in classical Weyl group two-sided cells of types `B_n, C_n, D_n`), `E_{M, P}(X)` is
integrally positive (`ℤ_{≥ 0}`) and positive (`ℝ_{≥ 0}`). -/
theorem elemAbelianTwo_lusztigNewModule_integrallyPositive (d : ℕ) (X : Type) [Fintype X]
    [MulAction (Fin d → Multiplicative (ZMod 2)) X]
    (M P : Subgroup (Fin d → Multiplicative (ZMod 2))) (hMP : M ≤ P) :
    IsIntegrallyPositiveModule (KGAlgebra (Fin d → Multiplicative (ZMod 2)) X)
      (canonicalBasisSet (Fin d → Multiplicative (ZMod 2)) X)
      (LusztigNewModule (Fin d → Multiplicative (ZMod 2)) X M P (isNormalPair_of_le_comm hMP)) ∧
    IsPositiveModule (KGAlgebra (Fin d → Multiplicative (ZMod 2)) X)
      (canonicalBasisSet (Fin d → Multiplicative (ZMod 2)) X)
      (LusztigNewModule (Fin d → Multiplicative (ZMod 2)) X M P (isNormalPair_of_le_comm hMP)) :=
  ⟨lusztigNewModule_integrallyPositive _ X M P (isNormalPair_of_le_comm hMP),
    lusztigNewModule_positive _ X M P (isNormalPair_of_le_comm hMP)⟩

/-- Restriction (pullback) of a left `B`-module `M` along a `ℂ`-algebra map `φ : A →ₐ[ℂ] B`. -/
def PullbackModule {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (_φ : A →ₐ[ℂ] B) (M : Type*) :=
  M

instance pullbackModuleAddCommGroup {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (φ : A →ₐ[ℂ] B) (M : Type*) [AddCommGroup M] : AddCommGroup (PullbackModule φ M) :=
  ‹AddCommGroup M›

instance pullbackModuleComplex {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (φ : A →ₐ[ℂ] B) (M : Type*) [AddCommGroup M] [Module ℂ M] :
    Module ℂ (PullbackModule φ M) :=
  ‹Module ℂ M›

instance pullbackModuleFinite {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (φ : A →ₐ[ℂ] B) (M : Type*) [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M] :
    Module.Finite ℂ (PullbackModule φ M) :=
  ‹Module.Finite ℂ M›

instance pullbackModuleAction {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (φ : A →ₐ[ℂ] B) (M : Type*) [AddCommGroup M] [Module B M] :
    Module A (PullbackModule φ M) :=
  Module.compHom M φ.toRingHom

instance pullbackModuleTower {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (φ : A →ₐ[ℂ] B) (M : Type*) [AddCommGroup M] [Module ℂ M] [Module B M]
    [IsScalarTower ℂ B M] : IsScalarTower ℂ A (PullbackModule φ M) :=
  ⟨fun c a (m : M) =>
    (congrArg (fun b : B => @HSMul.hSMul B M M instHSMul b m) (φ.map_smul_of_tower c a)).trans
      (smul_assoc c (φ a) m)⟩

/-- **Based-Algebra Positivity Transport (G. Lusztig, arXiv:2510.21499v2, Section 7.3(a)).**
For any `ℂ`-algebra `J` equipped with a distinguished subset `B_J ⊆ J` and any `ℂ`-algebra
homomorphism `φ : J →ₐ[ℂ] ℂ ⊗_ℤ K_G(X × X)` mapping `B_J` into Lusztig's canonical vector-bundle
basis `0.1(a)` (in particular any basis-preserving isomorphism `J_c ≃ₐ[ℂ] ℂ ⊗_ℤ K_{G_c}(X_c²)`),
every new module `E_{H, H'}(X)` (`H ⊴ H' ≤ G`) pulled back to `(J, B_J)` is both integrally positive
(`ℕ = ℤ_{≥ 0}`) and positive (`ℝ_{≥ 0}`). -/
theorem basedTransport_lusztigNewModule_integrallyPositive
    {J : Type*} [Ring J] [Algebra ℂ J] (BJ : Set J)
    (G X : Type) [Group G] [Fintype G] [Fintype X] [MulAction G X]
    (φ : J →ₐ[ℂ] KGAlgebra G X) (hφ : ∀ t ∈ BJ, φ t ∈ canonicalBasisSet G X)
    (H H' : Subgroup G) (hpair : IsNormalPair H H') :
    IsIntegrallyPositiveModule J BJ
      (PullbackModule φ (LusztigNewModule G X H H' hpair)) := by
  rcases lusztigNewModule_integrallyPositive G X H H' hpair with ⟨n, b, hb⟩
  exact ⟨n, b, fun t ht i j => hb (φ t) (hφ t ht) i j⟩

/-- `ℝ_{≥ 0}`-positivity transport corollary for `(J, B_J)` (G. Lusztig, arXiv:2510.21499v2,
Sections 7.2 and 7.3(a)). -/
theorem basedTransport_lusztigNewModule_positive
    {J : Type*} [Ring J] [Algebra ℂ J] (BJ : Set J)
    (G X : Type) [Group G] [Fintype G] [Fintype X] [MulAction G X]
    (φ : J →ₐ[ℂ] KGAlgebra G X) (hφ : ∀ t ∈ BJ, φ t ∈ canonicalBasisSet G X)
    (H H' : Subgroup G) (hpair : IsNormalPair H H') :
    IsPositiveModule J BJ
      (PullbackModule φ (LusztigNewModule G X H H' hpair)) :=
  (basedTransport_lusztigNewModule_integrallyPositive BJ G X φ hφ H H' hpair).isPositiveModule

/-- General positivity criterion for `IsPositiveModule`: for any module `M` that is positive over
`(A, B)`, the trace of every element `t ∈ B` on `M` is a nonnegative real number. -/
theorem trace_nonneg_of_isPositiveModule {A : Type*} [Ring A] [Algebra ℂ A] {B : Set A}
    {M : Type*} [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M] [Module A M]
    [IsScalarTower ℂ A M] (hpos : IsPositiveModule A B M) {t : A} (ht : t ∈ B) :
    ∃ r : ℝ, 0 ≤ r ∧ LinearMap.trace ℂ M (DistribSMul.toLinearMap ℂ M t) = (r : ℂ) := by
  rcases hpos with ⟨n, b, hb⟩
  let rFn : Fin n → ℝ := fun i => (Classical.indefiniteDescription _ (hb t ht i i)).1
  have hr_nn : ∀ i : Fin n, 0 ≤ rFn i := fun i =>
    (Classical.indefiniteDescription _ (hb t ht i i)).2.1
  have hr_eq : ∀ i : Fin n, (b.repr (t • b i)) i = (rFn i : ℂ) := fun i =>
    (Classical.indefiniteDescription _ (hb t ht i i)).2.2
  refine ⟨∑ i : Fin n, rFn i, Finset.sum_nonneg fun i _ => hr_nn i, ?_⟩
  rw [LinearMap.trace_eq_matrix_trace ℂ b]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, DistribSMul.toLinearMap_apply,
    hr_eq, Complex.ofReal_sum]

/-! ### Section 5. All seven exceptional Weyl-group cell families (43 normal subgroup pairs) -/

/-- Point-stabilizer subgroup `{σ ∈ S_n | σ k = k}` in `Equiv.Perm (Fin n)`. -/
def fixElem {n : ℕ} (k : Fin n) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {σ | σ k = k}
  one_mem' := rfl
  mul_mem' {σ _} hσ hτ := (congrArg σ hτ).trans hσ
  inv_mem' {σ} hσ := (congrArg σ.symm hσ).symm.trans (σ.symm_apply_apply k)

/-- Two-block subgroup `{σ ∈ S_n | ∀ i, p (σ i) = p i}` preserving `p : Fin n → Bool`. -/
def blockStab {n : ℕ} (p : Fin n → Bool) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {σ | ∀ i : Fin n, p (σ i) = p i}
  one_mem' _ := rfl
  mul_mem' {_ τ} hσ hτ i := (hσ (τ i)).trans (hτ i)
  inv_mem' {σ} hσ i := (hσ (σ.symm i)).symm.trans (congrArg p (σ.apply_symm_apply i))

/-- Young subgroup `H_{21} ≤ S_3` (order `2`). -/
def s3H21 : Subgroup (Equiv.Perm (Fin 3)) := fixElem 0
/-- Involution `τ_4 = (0 3)(1 2) ∈ S_4` defining `H̃_4 = Z_{S_4}(τ_4) ≅ D_8`. -/
def s4Tau : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2
/-- Young subgroup `H_{31} ≤ S_4` (order `6`). -/
def s4H31 : Subgroup (Equiv.Perm (Fin 4)) := fixElem 3
/-- Young subgroup `H_{22} = Stab({0, 3}) ∩ Stab({1, 2}) ≤ S_4` (order `4`). -/
def s4H22 : Subgroup (Equiv.Perm (Fin 4)) := blockStab fun i => (i == 0) || (i == 3)
/-- Young subgroup `H_{211} = {1, (0 3)} ≤ H_{22} ≤ S_4` (order `2`). -/
def s4H211 : Subgroup (Equiv.Perm (Fin 4)) := fixElem 1 ⊓ fixElem 2
/-- Dihedral subgroup `H̃_4 = Z_{S_4}((0 3)(1 2)) ≤ S_4` (order `8`). -/
def s4H4Tilde : Subgroup (Equiv.Perm (Fin 4)) := Centralizer (Equiv.Perm (Fin 4)) s4Tau
/-- Double transposition `τ_5 = (0 3)(1 2) ∈ S_5` fixing `4`, defining `H̃_5 ≅ D_8`. -/
def s5Tau : Equiv.Perm (Fin 5) := Equiv.swap 0 3 * Equiv.swap 1 2
/-- Young subgroup `H_{41} ≤ S_5` (order `24`). -/
def s5H41 : Subgroup (Equiv.Perm (Fin 5)) := fixElem 4
/-- Young subgroup `H_{32} = Stab({0, 1, 2}) ∩ Stab({3, 4}) ≤ S_5` (order `12`). -/
def s5H32 : Subgroup (Equiv.Perm (Fin 5)) := blockStab fun i => (i == 0) || (i == 1) || (i == 2)
/-- Young subgroup `H_{311} ≤ H_{32} ≤ S_5` (order `6`, normal in `H_{32}`). -/
def s5H311 : Subgroup (Equiv.Perm (Fin 5)) := fixElem 3 ⊓ fixElem 4
/-- Young subgroup `H_{2111} = {1, (3 4)} ⊴ H_{32} ≤ S_5` (order `2`, quotient `S_3`). -/
def s5H2111a : Subgroup (Equiv.Perm (Fin 5)) := fixElem 0 ⊓ (fixElem 1 ⊓ fixElem 2)
/-- Young subgroup `H_{221} = Stab({0, 3}) ∩ Stab({1, 2}) ∩ Fix(4) ≤ S_5` (order `4`). -/
def s5H221 : Subgroup (Equiv.Perm (Fin 5)) :=
  fixElem 4 ⊓ blockStab fun i => (i == 0) || (i == 3)
/-- Conjugate Young subgroup `H'_{2111} = {1, (0 3)} ⊴ H_{221} ≤ S_5` (order `2`). -/
def s5H2111b : Subgroup (Equiv.Perm (Fin 5)) := fixElem 1 ⊓ (fixElem 2 ⊓ fixElem 4)
/-- Dihedral subgroup `H̃_5 = Fix(4) ∩ Z_{S_5}((0 3)(1 2)) ≤ S_5` (order `8`). -/
def s5H5Tilde : Subgroup (Equiv.Perm (Fin 5)) :=
  fixElem 4 ⊓ Centralizer (Equiv.Perm (Fin 5)) s5Tau

/-- The seven exceptional Weyl-group two-sided cell families (`G_c = S_n`, `1 ≤ n ≤ 5`) classified
in G. Lusztig, Represent. Theory 23 (2019), 439–461, Sections 3.2–3.8. -/
inductive ExceptionalFamily : Type
  | c1_S1 : ExceptionalFamily
  | c2_S2 : ExceptionalFamily
  | c3_S2 : ExceptionalFamily
  | c4_S3_G2 : ExceptionalFamily
  | c5_S3_E : ExceptionalFamily
  | c11_S4_F4 : ExceptionalFamily
  | c17_S5_E8 : ExceptionalFamily

/-- Symmetric-group degree `n` such that `G_c = Equiv.Perm (Fin F.deg)`. -/
def ExceptionalFamily.deg : ExceptionalFamily → ℕ
  | .c1_S1 => 1
  | .c2_S2 => 2
  | .c3_S2 => 2
  | .c4_S3_G2 => 3
  | .c5_S3_E => 3
  | .c11_S4_F4 => 4
  | .c17_S5_E8 => 5

/-- Complete list `Θ_c` of subgroup pairs `(H, H')` in `G_c = S_n` parametrizing the new
representations in each of the seven exceptional cell families (`1 + 2 + 3 + 4 + 5 + 11 + 17 = 43`
pairs, matching G. Lusztig, Represent. Theory 23 (2019), 439–461, Sections 3.2–3.8). -/
def ExceptionalFamily.thetaList :
    (F : ExceptionalFamily) →
      List (Subgroup (Equiv.Perm (Fin F.deg)) × Subgroup (Equiv.Perm (Fin F.deg)))
  | .c1_S1 => [(⊥, ⊤)]
  | .c2_S2 => [(⊥, ⊤), (⊤, ⊤)]
  | .c3_S2 => [(⊥, ⊤), (⊤, ⊤), (⊥, ⊥)]
  | .c4_S3_G2 => [(⊥, ⊤), (⊥, s3H21), (s3H21, s3H21), (⊤, ⊤)]
  | .c5_S3_E => [(⊥, ⊤), (⊥, s3H21), (s3H21, s3H21), (⊤, ⊤), (⊥, ⊥)]
  | .c11_S4_F4 =>
      [(⊥, ⊤), (⊥, s4H31), (⊥, s4H22), (⊥, s4H211), (s4H211, s4H22), (s4H22, s4H4Tilde),
       (s4H211, s4H211), (s4H31, s4H31), (⊤, ⊤), (s4H22, s4H22), (s4H4Tilde, s4H4Tilde)]
  | .c17_S5_E8 =>
      [(⊥, ⊤), (⊥, s5H41), (⊥, s5H32), (⊥, s5H311), (⊥, s5H221), (⊥, s5H2111a),
       (s5H2111a, s5H32), (s5H2111b, s5H221), (s5H311, s5H32), (s5H221, s5H5Tilde),
       (s5H221, s5H221), (s5H32, s5H32), (s5H2111a, s5H2111a), (s5H311, s5H311),
       (s5H41, s5H41), (⊤, ⊤), (s5H5Tilde, s5H5Tilde)]

/-- The seven exceptional `Θ_c` lists have sizes `[1, 2, 3, 4, 5, 11, 17]`, summing to `43`. -/
theorem exceptionalTheta_total_count :
    ([ExceptionalFamily.c1_S1, .c2_S2, .c3_S2, .c4_S3_G2, .c5_S3_E, .c11_S4_F4, .c17_S5_E8].map
      fun F => F.thetaList.length) = [1, 2, 3, 4, 5, 11, 17] ∧
    ([ExceptionalFamily.c1_S1, .c2_S2, .c3_S2, .c4_S3_G2, .c5_S3_E, .c11_S4_F4, .c17_S5_E8].map
      fun F => F.thetaList.length).sum = 43 :=
  ⟨rfl, rfl⟩

private lemma isNormalPair_s4H211_s4H22 : IsNormalPair s4H211 s4H22 := by
  let p : Fin 4 → Bool := fun i => (i == 0) || (i == 3)
  have hfix : ∀ h ∈ s4H211, ∀ j : Fin 4, p j = false → h j = j := by
    rintro h ⟨h1, h2⟩ j hj; have : h 1 = 1 := h1; have : h 2 = 2 := h2
    fin_cases j <;> simp_all [p]
  refine ⟨fun h hh i => ?_, fun h hh g hg => ?_⟩
  · change p (h i) = p i; cases hi : p i
    · rw [hfix h hh i hi, hi]
    · by_contra hf; simp only [Bool.not_eq_true] at hf
      have := h.injective (hfix h hh (h i) hf); simp_all
  · have hgi : ∀ k : Fin 4, p k = false → (g * h * g⁻¹) k = k := fun k hk => by
      change g (h (g⁻¹ k)) = k; rw [hfix h hh _ ((s4H22.inv_mem hg k).trans hk)]
      exact g.apply_symm_apply k
    exact ⟨hgi 1 rfl, hgi 2 rfl⟩

private lemma isNormalPair_s4H22_s4H4Tilde : IsNormalPair s4H22 s4H4Tilde := by
  let p : Fin 4 → Bool := fun i => (i == 0) || (i == 3)
  have htau : ∀ i j : Fin 4, p j = p i ↔ j = i ∨ j = s4Tau i := fun i j => by
    fin_cases i <;> fin_cases j <;> simp [p, s4Tau, Equiv.swap_apply_def]
  have hts : ∀ k : Fin 4, s4Tau (s4Tau k) = k := fun k => by
    fin_cases k <;> simp [s4Tau, Equiv.swap_apply_def]
  refine ⟨fun h hh => mem_centralizer_elem.mpr (Equiv.ext fun i => ?_), fun h hh g hg i => ?_⟩
  · have h1 := (htau i (h i)).mp (hh i)
    have h2 := (htau (s4Tau i) (h (s4Tau i))).mp (hh (s4Tau i))
    have hne : h (s4Tau i) ≠ h i := fun e => by
      have := h.injective e; fin_cases i <;> simp [s4Tau, Equiv.swap_apply_def] at this
    change s4Tau (h i) = h (s4Tau i)
    rcases h1 with e1 | e1 <;> rcases h2 with e2 | e2 <;> simp_all
  · have hgt : ∀ k : Fin 4, g (s4Tau k) = s4Tau (g k) := fun k =>
      (Equiv.congr_fun (mem_centralizer_elem.mp hg) k).symm
    change p (g (h (g⁻¹ i))) = p i
    rcases (htau (g⁻¹ i) (h (g⁻¹ i))).mp (hh (g⁻¹ i)) with e | e
    · rw [e]; exact congrArg p (g.apply_symm_apply i)
    · rw [e, hgt]; have hgs : g (g⁻¹ i) = i := g.apply_symm_apply i
      rw [hgs]; exact (htau i (s4Tau i)).mpr (Or.inr rfl)

private lemma isNormalPair_s5H2111a_s5H32 : IsNormalPair s5H2111a s5H32 := by
  let p : Fin 5 → Bool := fun i => (i == 0) || (i == 1) || (i == 2)
  have hfix : ∀ h ∈ s5H2111a, ∀ j : Fin 5, p j = true → h j = j := by
    rintro h ⟨h0, h1, h2⟩ j hj
    have : h 0 = 0 := h0; have : h 1 = 1 := h1; have : h 2 = 2 := h2
    fin_cases j <;> simp_all [p]
  refine ⟨fun h hh i => ?_, fun h hh g hg => ?_⟩
  · change p (h i) = p i; cases hi : p i
    · by_contra hf; simp only [Bool.not_eq_false] at hf
      have := h.injective (hfix h hh (h i) hf); simp_all
    · rw [hfix h hh i hi, hi]
  · have hgi : ∀ k : Fin 5, p k = true → (g * h * g⁻¹) k = k := fun k hk => by
      change g (h (g⁻¹ k)) = k; rw [hfix h hh _ ((s5H32.inv_mem hg k).trans hk)]
      exact g.apply_symm_apply k
    exact ⟨hgi 0 rfl, hgi 1 rfl, hgi 2 rfl⟩

private lemma isNormalPair_s5H311_s5H32 : IsNormalPair s5H311 s5H32 := by
  let p : Fin 5 → Bool := fun i => (i == 0) || (i == 1) || (i == 2)
  have hfix : ∀ h ∈ s5H311, ∀ j : Fin 5, p j = false → h j = j := by
    rintro h ⟨h3, h4⟩ j hj; have : h 3 = 3 := h3; have : h 4 = 4 := h4
    fin_cases j <;> simp_all [p]
  refine ⟨fun h hh i => ?_, fun h hh g hg => ?_⟩
  · change p (h i) = p i; cases hi : p i
    · rw [hfix h hh i hi, hi]
    · by_contra hf; simp only [Bool.not_eq_true] at hf
      have := h.injective (hfix h hh (h i) hf); simp_all
  · have hgi : ∀ k : Fin 5, p k = false → (g * h * g⁻¹) k = k := fun k hk => by
      change g (h (g⁻¹ k)) = k; rw [hfix h hh _ ((s5H32.inv_mem hg k).trans hk)]
      exact g.apply_symm_apply k
    exact ⟨hgi 3 rfl, hgi 4 rfl⟩

private lemma isNormalPair_s5H2111b_s5H221 : IsNormalPair s5H2111b s5H221 := by
  let p : Fin 5 → Bool := fun i => (i == 0) || (i == 3)
  have hfix : ∀ h ∈ s5H2111b, ∀ j : Fin 5, p j = false → h j = j := by
    rintro h ⟨h1, h2, h4⟩ j hj
    have : h 1 = 1 := h1; have : h 2 = 2 := h2; have : h 4 = 4 := h4
    fin_cases j <;> simp_all [p]
  refine ⟨fun h hh => ⟨hh.2.2, fun i => ?_⟩, fun h hh g ⟨_, hg⟩ => ?_⟩
  · change p (h i) = p i; cases hi : p i
    · rw [hfix h hh i hi, hi]
    · by_contra hf; simp only [Bool.not_eq_true] at hf
      have := h.injective (hfix h hh (h i) hf); simp_all
  · have hgb : g⁻¹ ∈ blockStab p := (blockStab p).inv_mem hg
    have hgi : ∀ k : Fin 5, p k = false → (g * h * g⁻¹) k = k := fun k hk => by
      change g (h (g⁻¹ k)) = k; rw [hfix h hh _ ((hgb k).trans hk)]; exact g.apply_symm_apply k
    exact ⟨hgi 1 rfl, hgi 2 rfl, hgi 4 rfl⟩

private lemma s5Tau_val : s5Tau 0 = 3 ∧ s5Tau 1 = 2 ∧ s5Tau 2 = 1 ∧ s5Tau 3 = 0 ∧ s5Tau 4 = 4 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private lemma isNormalPair_s5H221_s5H5Tilde : IsNormalPair s5H221 s5H5Tilde := by
  let p : Fin 5 → Bool := fun i => (i == 0) || (i == 3)
  rcases s5Tau_val with ⟨ht0, ht1, ht2, ht3, ht4⟩
  have htau : ∀ i : Fin 5, i ≠ 4 → ∀ j : Fin 5, j ≠ 4 → (p j = p i ↔ j = i ∨ j = s5Tau i) := by
    intro i hi j hj; fin_cases i <;> fin_cases j <;> simp_all [p]
  have hts : ∀ k : Fin 5, s5Tau (s5Tau k) = k := fun k => by fin_cases k <;> simp_all
  have hsi4 : ∀ k : Fin 5, k ≠ 4 → s5Tau k ≠ 4 := fun k hk => by fin_cases k <;> simp_all
  have hsne : ∀ k : Fin 5, k ≠ 4 → s5Tau k ≠ k := fun k hk => by fin_cases k <;> simp_all
  have hne4 : ∀ {h : Equiv.Perm (Fin 5)}, h 4 = 4 → ∀ i : Fin 5, i ≠ 4 → h i ≠ 4 :=
    fun {h} h4 i hi e => hi (h.injective (e.trans h4.symm))
  refine ⟨fun h ⟨h4, hp⟩ => ⟨h4, mem_centralizer_elem.mpr (Equiv.ext fun i => ?_)⟩,
    fun h ⟨h4, hp⟩ g ⟨g4, hg⟩ => ⟨(fixElem 4).mul_mem ((fixElem 4).mul_mem g4 h4)
      ((fixElem 4).inv_mem g4), fun i => ?_⟩⟩
  · have h4' : h 4 = 4 := h4
    change s5Tau (h i) = h (s5Tau i)
    by_cases hi : i = 4
    · rw [hi, ht4, h4', ht4]
    · have h1 := (htau i hi (h i) (hne4 h4' i hi)).mp (hp i)
      have h2 := (htau (s5Tau i) (hsi4 i hi) (h (s5Tau i)) (hne4 h4' _ (hsi4 i hi))).mp
        (hp (s5Tau i))
      have hne : h (s5Tau i) ≠ h i := fun e => hsne i hi (h.injective e)
      rcases h1 with e1 | e1 <;> rcases h2 with e2 | e2
      · rw [e1, e2]
      · exact False.elim (hne ((e2.trans (hts i)).trans e1.symm))
      · exact False.elim (hne (e2.trans e1.symm))
      · rw [e1, e2]
  · have h4' : h 4 = 4 := h4
    have hf4 : (g * h * g⁻¹) 4 = 4 :=
      (fixElem 4).mul_mem ((fixElem 4).mul_mem g4 h4) ((fixElem 4).inv_mem g4)
    by_cases hi : i = 4
    · rw [hi]; change p ((g * h * g⁻¹) 4) = p 4; rw [hf4]
    · have hgi4 : g⁻¹ i ≠ 4 := hne4 ((fixElem 4).inv_mem g4) i hi
      have hgt : ∀ k : Fin 5, g (s5Tau k) = s5Tau (g k) := fun k =>
        (Equiv.congr_fun (mem_centralizer_elem.mp hg) k).symm
      have hgs : g (g⁻¹ i) = i := g.apply_symm_apply i
      change p (g (h (g⁻¹ i))) = p i
      rcases (htau _ hgi4 _ (hne4 h4' _ hgi4)).mp (hp (g⁻¹ i)) with e | e
      · rw [e, hgs]
      · rw [e, hgt, hgs]; exact (htau i hi (s5Tau i) (hsi4 i hi)).mpr (Or.inr rfl)

/-- Every one of the `43` subgroup pairs `(H, H') ∈ Θ_c` across all seven exceptional cell
families (`G_2, F_4, E_6, E_7, E_8`) satisfies `IsNormalPair H H'` (`H ⊴ H' ≤ G_c`). -/
theorem exceptionalTheta_all_isNormalPair (F : ExceptionalFamily)
    (p : Subgroup (Equiv.Perm (Fin F.deg)) × Subgroup (Equiv.Perm (Fin F.deg)))
    (hp : p ∈ F.thetaList) : IsNormalPair p.1 p.2 := by
  cases F <;> simp only [ExceptionalFamily.thetaList, List.mem_cons, List.not_mem_nil,
    or_false] at hp
  · subst hp; exact isNormalPair_bot _
  · rcases hp with rfl | rfl; exacts [isNormalPair_bot _, isNormalPair_self _]
  · rcases hp with rfl | rfl | rfl
    exacts [isNormalPair_bot _, isNormalPair_self _, isNormalPair_bot _]
  · rcases hp with rfl | rfl | rfl | rfl
    exacts [isNormalPair_bot _, isNormalPair_bot _, isNormalPair_self _, isNormalPair_self _]
  · rcases hp with rfl | rfl | rfl | rfl | rfl
    exacts [isNormalPair_bot _, isNormalPair_bot _, isNormalPair_self _, isNormalPair_self _,
      isNormalPair_bot _]
  · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [isNormalPair_bot _, isNormalPair_bot _, isNormalPair_bot _, isNormalPair_bot _,
      isNormalPair_s4H211_s4H22, isNormalPair_s4H22_s4H4Tilde, isNormalPair_self _,
      isNormalPair_self _, isNormalPair_self _, isNormalPair_self _, isNormalPair_self _]
  · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    exacts [isNormalPair_bot _, isNormalPair_bot _, isNormalPair_bot _, isNormalPair_bot _,
      isNormalPair_bot _, isNormalPair_bot _, isNormalPair_s5H2111a_s5H32,
      isNormalPair_s5H2111b_s5H221, isNormalPair_s5H311_s5H32, isNormalPair_s5H221_s5H5Tilde,
      isNormalPair_self _, isNormalPair_self _, isNormalPair_self _, isNormalPair_self _,
      isNormalPair_self _, isNormalPair_self _, isNormalPair_self _]

/-- **Unconditional Integral and Real Positivity for All Seven Exceptional Cell Families (All 43
Pairs `(H, H') ∈ Θ_c`, Including All 16 Strictly Interpolating Pairs).**
For every exceptional family `F` (`G_c = S_n`, `1 ≤ n ≤ 5`), every finite `G_c`-set `X`, and every
pair `(H, H') ∈ F.thetaList` (covering all `43` rows of G. Lusztig, Represent. Theory 23
(2019), 439–461, Sections 3.2–3.11), `E_{H, H'}(X)` is both integrally positive (`ℤ_{≥ 0}`) and
positive (`ℝ_{≥ 0}`) over `(ℂ ⊗_ℤ K_{G_c}(X × X), canonicalBasisSet G_c X)`. -/
theorem exceptionalTheta_all_integrallyPositive (F : ExceptionalFamily) (X : Type) [Fintype X]
    [MulAction (Equiv.Perm (Fin F.deg)) X]
    (p : Subgroup (Equiv.Perm (Fin F.deg)) × Subgroup (Equiv.Perm (Fin F.deg)))
    (hp : p ∈ F.thetaList) :
    IsIntegrallyPositiveModule (KGAlgebra (Equiv.Perm (Fin F.deg)) X)
      (canonicalBasisSet (Equiv.Perm (Fin F.deg)) X)
      (LusztigNewModule (Equiv.Perm (Fin F.deg)) X p.1 p.2
        (exceptionalTheta_all_isNormalPair F p hp)) ∧
    IsPositiveModule (KGAlgebra (Equiv.Perm (Fin F.deg)) X)
      (canonicalBasisSet (Equiv.Perm (Fin F.deg)) X)
      (LusztigNewModule (Equiv.Perm (Fin F.deg)) X p.1 p.2
        (exceptionalTheta_all_isNormalPair F p hp)) :=
  ⟨lusztigNewModule_integrallyPositive _ X p.1 p.2 (exceptionalTheta_all_isNormalPair F p hp),
    lusztigNewModule_positive _ X p.1 p.2 (exceptionalTheta_all_isNormalPair F p hp)⟩

/-- **Non-Abelian Quotient Witness in Exceptional Type `E_8`.**
For the strictly interpolating pair `(H_{2111}, H_{32}) ∈ Θ_c` in the `|c| = 17` cell of `E_8`
(`G_c = S_5`), restriction to `{0, 1, 2}` defines a surjective group homomorphism
`φ : ↥s5H32 →* Equiv.Perm (Fin 3)` with exact kernel `s5H2111a.subgroupOf s5H32`, so
`H_{32} / H_{2111} ≃* S_3` is strictly non-abelian of order `6`, while `E_{H_{2111}, H_{32}}(X)` is
unconditionally `ℤ_{≥ 0}`-positive for every finite `S_5`-set `X`. -/
theorem e8_h32_quot_h2111_equiv_sym3 :
    IsNormalPair s5H2111a s5H32 ∧
    ∃ φ : ↥s5H32 →* Equiv.Perm (Fin 3),
      Function.Surjective φ ∧
      (∀ g : ↥s5H32, g ∈ φ.ker ↔ g.1 ∈ s5H2111a) ∧
      ∃ a b : Equiv.Perm (Fin 3), a * b ≠ b * a := by
  let emb : Fin 3 → Fin 5 := fun i => ⟨i.1, by omega⟩
  have hp_lt : ∀ j : Fin 5, ((j == 0) || (j == 1) || (j == 2)) = true ↔ j.1 < 3 := fun j => by
    fin_cases j <;> simp
  have hmap : ∀ (g : ↥s5H32) (i : Fin 3), (g.1 (emb i)).1 < 3 := fun g i =>
    (hp_lt _).mp ((g.2 (emb i)).trans ((hp_lt (emb i)).mpr i.2))
  let φ : ↥s5H32 →* Equiv.Perm (Fin 3) :=
    { toFun := fun g =>
        { toFun := fun i => ⟨(g.1 (emb i)).1, hmap g i⟩
          invFun := fun i => ⟨(g.1⁻¹ (emb i)).1, hmap g⁻¹ i⟩
          left_inv := fun i => Fin.ext (by
            have he : emb ⟨(g.1 (emb i)).1, hmap g i⟩ = g.1 (emb i) := Fin.ext rfl
            change (g.1⁻¹ (emb ⟨(g.1 (emb i)).1, hmap g i⟩)).1 = i.1
            rw [he]; exact congrArg Fin.val (g.1.symm_apply_apply (emb i)))
          right_inv := fun i => Fin.ext (by
            have he : emb ⟨(g.1⁻¹ (emb i)).1, hmap g⁻¹ i⟩ = g.1⁻¹ (emb i) := Fin.ext rfl
            change (g.1 (emb ⟨(g.1⁻¹ (emb i)).1, hmap g⁻¹ i⟩)).1 = i.1
            rw [he]; exact congrArg Fin.val (g.1.apply_symm_apply (emb i))) }
      map_one' := Equiv.ext fun _ => Fin.ext rfl
      map_mul' := fun g₁ g₂ => Equiv.ext fun i => Fin.ext (by
        have he : emb ⟨(g₂.1 (emb i)).1, hmap g₂ i⟩ = g₂.1 (emb i) := Fin.ext rfl
        change (g₁.1 (g₂.1 (emb i))).1 = (g₁.1 (emb ⟨(g₂.1 (emb i)).1, hmap g₂ i⟩)).1; rw [he]) }
  refine ⟨isNormalPair_s5H2111a_s5H32, φ, fun τ => ?_, fun g => ?_,
    Equiv.swap 0 1, Equiv.swap 1 2, fun h => ?_⟩
  · let lf : Fin 5 → Fin 5 := fun j => if hj : j.1 < 3 then emb (τ ⟨j.1, hj⟩) else j
    let li : Fin 5 → Fin 5 := fun j => if hj : j.1 < 3 then emb (τ.symm ⟨j.1, hj⟩) else j
    let σ : Equiv.Perm (Fin 5) :=
      { toFun := lf, invFun := li
        left_inv := fun j => by
          by_cases hj : j.1 < 3
          · dsimp only [lf, li]; rw [dif_pos hj, dif_pos (τ ⟨j.1, hj⟩).2]; simp [emb]
          · dsimp only [lf, li]; rw [dif_neg hj, dif_neg hj]
        right_inv := fun j => by
          by_cases hj : j.1 < 3
          · dsimp only [lf, li]; rw [dif_pos hj, dif_pos (τ.symm ⟨j.1, hj⟩).2]; simp [emb]
          · dsimp only [lf, li]; rw [dif_neg hj, dif_neg hj] }
    have hσ : σ ∈ s5H32 := fun j => by
      by_cases hj : j.1 < 3
      · have h1 : (σ j).1 < 3 := by change (lf j).1 < 3; simp [lf, hj, emb]
        change ((σ j == 0) || (σ j == 1) || (σ j == 2)) = ((j == 0) || (j == 1) || (j == 2))
        rw [(hp_lt _).mpr h1, (hp_lt _).mpr hj]
      · have h1 : σ j = j := dif_neg hj; rw [h1]
    exact ⟨⟨σ, hσ⟩, Equiv.ext fun i => Fin.ext (by change (lf (emb i)).1 = (τ i).1; simp [lf, emb])⟩
  · refine ⟨fun hk => ?_, fun ⟨h0, h1, h2⟩ => Equiv.ext fun i => ?_⟩
    · have hi : ∀ i : Fin 3, g.1 (emb i) = emb i := fun i => by
        have : (g.1 (emb i)).1 = i.1 := congrArg Fin.val (Equiv.congr_fun hk i)
        exact Fin.ext this
      exact ⟨hi 0, hi 1, hi 2⟩
    · have h0' : (g.1 0).1 = 0 := congrArg Fin.val (h0 : g.1 0 = 0)
      have h1' : (g.1 1).1 = 1 := congrArg Fin.val (h1 : g.1 1 = 1)
      have h2' : (g.1 2).1 = 2 := congrArg Fin.val (h2 : g.1 2 = 2)
      fin_cases i
      · exact Fin.ext h0'
      · exact Fin.ext h1'
      · exact Fin.ext h2'
  · have := Equiv.congr_fun h 0; simp [Equiv.swap_apply_def] at this

/-- **Beyond `Θ_c`: Alternating-Group Pairs `(A_n, S_n)` for All `n : ℕ`.**
For every `n : ℕ` and every finite `S_n`-set `X`, the normal subgroup pair
`(Equiv.Perm.sign.ker, ⊤)` (`A_n ⊴ S_n`, outside `Θ_c` for `n ∈ {3, 4, 5}`) yields an integrally
positive and positive `ℂ ⊗_ℤ K_{S_n}(X × X)`-module. -/
theorem alternating_pair_integrallyPositive (n : ℕ) (X : Type) [Fintype X]
    [MulAction (Equiv.Perm (Fin n)) X] :
    IsIntegrallyPositiveModule (KGAlgebra (Equiv.Perm (Fin n)) X)
      (canonicalBasisSet (Equiv.Perm (Fin n)) X)
      (LusztigNewModule (Equiv.Perm (Fin n)) X Equiv.Perm.sign.ker ⊤
        (isNormalPair_top Equiv.Perm.sign.ker)) ∧
    IsPositiveModule (KGAlgebra (Equiv.Perm (Fin n)) X)
      (canonicalBasisSet (Equiv.Perm (Fin n)) X)
      (LusztigNewModule (Equiv.Perm (Fin n)) X Equiv.Perm.sign.ker ⊤
        (isNormalPair_top Equiv.Perm.sign.ker)) :=
  ⟨lusztigNewModule_integrallyPositive _ X _ ⊤ (isNormalPair_top _),
    lusztigNewModule_positive _ X _ ⊤ (isNormalPair_top _)⟩

end Arxiv251021499

end
