/-
Copyright (c) 2026 Shubham Milind Phal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shubham Milind Phal, Gemini (Google DeepMind)
-/
module

public import Arxiv251021499.EquivariantKTheory

/-!
# Integral positivity for equivariant `K`-theory modules and Weyl group representations

Root module for the Lean 4 formalization on G. Lusztig, arXiv:2510.21499 (Conjecture 0.3 of v1 and
Section 7.5(c) of v2). Re-exports `Arxiv251021499.EquivariantKTheory` (Sections 1–5: universal
nonnegative-integer positivity and dimension formula for `E_{H, H'}(X)` for all normal pairs
`H ⊴ H' ≤ G`, equivariant Artin-Wedderburn isomorphism, abelian and transport corollaries, and all
43 exceptional cell pairs `Θ_c`) and proves Section 6: the direct type-`G_2` Iwahori-Hecke algebra,
Kazhdan-Lusztig basis, asymptotic algebra `J(W(G_2))`, and bijective homomorphism `ψ`, proving
integral positivity of all new modules and non-positivity of all three non-special simples.
-/

@[expose] public section
set_option maxSynthPendingDepth 3
namespace Arxiv251021499

open scoped TensorProduct

/-! ### Section 6. Direct unconditional Kazhdan-Lusztig and `J(W(G_2))` resolution for type `G_2` -/

/-- The Weyl group `W(G_2)` (dihedral group of order `12`), decomposed into its three two-sided
cells: `one` (`ℓ = 0`), `mid b k` (`10` elements of length `k.1 + 1 ∈ {1..5}` starting with `s₁`
for `b = false` and `s₂` for `b = true`), and longest element `w0` (`(s₁ s₂)³`, `ℓ = 6`). -/
inductive WeylG2 : Type
  | one : WeylG2
  | mid : Bool → Fin 5 → WeylG2
  | w0 : WeylG2
  deriving DecidableEq

/-- Explicit bijection `WeylG2 → Fin 6 × Bool` (rotation `r^m`, reflection `s₁^b`, `r = s₂ s₁`). -/
def weylG2ToDihedral : WeylG2 → Fin 6 × Bool
  | .one => (0, false)
  | .mid false 0 => (0, true)
  | .mid false 1 => (5, false)
  | .mid false 2 => (5, true)
  | .mid false 3 => (4, false)
  | .mid false 4 => (4, true)
  | .mid true 0 => (1, true)
  | .mid true 1 => (1, false)
  | .mid true 2 => (2, true)
  | .mid true 3 => (2, false)
  | .mid true 4 => (3, true)
  | .w0 => (3, false)

/-- Inverse bijection `Fin 6 × Bool → WeylG2`. -/
def dihedralToWeylG2 : Fin 6 × Bool → WeylG2
  | (0, false) => .one
  | (0, true) => .mid false 0
  | (5, false) => .mid false 1
  | (5, true) => .mid false 2
  | (4, false) => .mid false 3
  | (4, true) => .mid false 4
  | (1, true) => .mid true 0
  | (1, false) => .mid true 1
  | (2, true) => .mid true 2
  | (2, false) => .mid true 3
  | (3, true) => .mid true 4
  | (3, false) => .w0

lemma weylG2_left_inv (w : WeylG2) : dihedralToWeylG2 (weylG2ToDihedral w) = w := by
  cases w with
  | one => rfl | w0 => rfl | mid b k => cases b <;> fin_cases k <;> rfl

lemma weylG2_right_inv (p : Fin 6 × Bool) : weylG2ToDihedral (dihedralToWeylG2 p) = p := by
  rcases p with ⟨m, b⟩; fin_cases m <;> cases b <;> rfl

instance instFintypeWeylG2 : Fintype WeylG2 :=
  Fintype.ofEquiv (Fin 6 × Bool)
    ⟨dihedralToWeylG2, weylG2ToDihedral, weylG2_right_inv, weylG2_left_inv⟩

def dihMul (p q : Fin 6 × Bool) : Fin 6 × Bool :=
  match p.2 with | false => (p.1 + q.1, q.2) | true => (p.1 - q.1, !q.2)

def dihInv (p : Fin 6 × Bool) : Fin 6 × Bool :=
  match p.2 with | false => (-p.1, false) | true => (p.1, true)

lemma weylG2_mul_assoc (a b c : WeylG2) :
    dihedralToWeylG2 (dihMul (weylG2ToDihedral (dihedralToWeylG2
      (dihMul (weylG2ToDihedral a) (weylG2ToDihedral b)))) (weylG2ToDihedral c)) =
    dihedralToWeylG2 (dihMul (weylG2ToDihedral a) (weylG2ToDihedral
      (dihedralToWeylG2 (dihMul (weylG2ToDihedral b) (weylG2ToDihedral c))))) := by
  rw [weylG2_right_inv, weylG2_right_inv]; congr 1
  rcases weylG2ToDihedral a with ⟨i, x⟩; rcases weylG2ToDihedral b with ⟨j, y⟩
  rcases weylG2ToDihedral c with ⟨k, z⟩
  cases x <;> cases y <;> cases z <;> simp only [dihMul, Bool.not_false, Bool.not_true,
    Prod.mk.injEq, and_true] <;> abel

lemma weylG2_one_mul (a : WeylG2) :
    dihedralToWeylG2 (dihMul (weylG2ToDihedral .one) (weylG2ToDihedral a)) = a := by
  rcases h : weylG2ToDihedral a with ⟨i, x⟩
  change dihedralToWeylG2 (0 + i, x) = a; rw [zero_add, ← h, weylG2_left_inv]

lemma weylG2_mul_one (a : WeylG2) :
    dihedralToWeylG2 (dihMul (weylG2ToDihedral a) (weylG2ToDihedral .one)) = a := by
  rcases h : weylG2ToDihedral a with ⟨i, x⟩
  cases x <;> simp only [dihMul, weylG2ToDihedral, add_zero, sub_zero, Bool.not_false] <;>
    rw [← h, weylG2_left_inv]

lemma weylG2_inv_mul (a : WeylG2) :
    dihedralToWeylG2 (dihMul (weylG2ToDihedral
      (dihedralToWeylG2 (dihInv (weylG2ToDihedral a)))) (weylG2ToDihedral a)) = .one := by
  rw [weylG2_right_inv]; rcases weylG2ToDihedral a with ⟨i, x⟩
  cases x <;> simp [dihInv, dihMul, dihedralToWeylG2]

instance instGroupWeylG2 : Group WeylG2 where
  mul a b := dihedralToWeylG2 (dihMul (weylG2ToDihedral a) (weylG2ToDihedral b))
  one := .one
  inv a := dihedralToWeylG2 (dihInv (weylG2ToDihedral a))
  mul_assoc := weylG2_mul_assoc
  one_mul := weylG2_one_mul
  mul_one := weylG2_mul_one
  inv_mul_cancel := weylG2_inv_mul

/-- Simple reflections `s₁ = sGenG2 false` and `s₂ = sGenG2 true` of `W(G_2)`. -/
def sGenG2 (b : Bool) : WeylG2 := .mid b 0

/-- Coxeter length `ℓ : W(G_2) → ℕ`. -/
def lengthG2 : WeylG2 → ℕ
  | .one => 0
  | .mid _ k => k.1 + 1
  | .w0 => 6

/-- Coxeter presentation of `W(G_2)`: order `12`, `s₁² = s₂² = 1`, `(s₁ s₂)³ = (s₂ s₁)³ = w₀`. -/
theorem weylG2_coxeter_relations :
    Fintype.card WeylG2 = 12 ∧
    sGenG2 false * sGenG2 false = 1 ∧
    sGenG2 true * sGenG2 true = 1 ∧
    (sGenG2 false * sGenG2 true) ^ 3 = .w0 ∧
    (sGenG2 true * sGenG2 false) ^ 3 = .w0 :=
  ⟨Fintype.card_of_bijective (f := weylG2ToDihedral)
      ⟨fun a b h => (weylG2_left_inv a).symm.trans ((congrArg dihedralToWeylG2 h).trans
        (weylG2_left_inv b)), fun p => ⟨dihedralToWeylG2 p, weylG2_right_inv p⟩⟩,
    rfl, rfl, rfl, rfl⟩

/-- The ring `ℤ[v, v⁻¹]` of Laurent polynomials over `ℤ`, realized as `ℤ →₀ ℤ`. -/
abbrev LaurentZ : Type := ℤ →₀ ℤ
/-- Monomial `v^n ∈ ℤ[v, v⁻¹]` (`n : ℤ`). -/
noncomputable def vPow (n : ℤ) : LaurentZ := Finsupp.single n 1
/-- Multiplication in `ℤ[v, v⁻¹]`. -/
noncomputable def laurentMul (p q : LaurentZ) : LaurentZ :=
  p.sum fun a c => q.sum fun b d => Finsupp.single (a + b) (c * d)
/-- Kazhdan-Lusztig bar involution `v^n ↦ v^{-n}` on `ℤ[v, v⁻¹]`. -/
noncomputable def barLaurent (p : LaurentZ) : LaurentZ := p.sum fun a c => Finsupp.single (-a) c
/-- Specialization `p(1) ∈ ℤ` at `v = 1`. -/
def evalOneLaurent (p : LaurentZ) : ℤ := p.sum fun _ c => c

private lemma laurentMul_single (a b c d : ℤ) :
    laurentMul (Finsupp.single a c) (Finsupp.single b d) = Finsupp.single (a + b) (c * d) := by
  unfold laurentMul; rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]

lemma laurentMul_zero_l (q : LaurentZ) : laurentMul 0 q = 0 := Finsupp.sum_zero_index
lemma laurentMul_zero_r (p : LaurentZ) : laurentMul p 0 = 0 := by
  unfold laurentMul; simp [Finsupp.sum_zero_index]

lemma laurentMul_add_l (p₁ p₂ q : LaurentZ) :
    laurentMul (p₁ + p₂) q = laurentMul p₁ q + laurentMul p₂ q := by
  unfold laurentMul; refine Finsupp.sum_add_index' (fun _ => by simp) fun a c₁ c₂ => ?_
  change (∑ b ∈ q.support, Finsupp.single (a + b) ((c₁ + c₂) * q b)) =
    (∑ b ∈ q.support, Finsupp.single (a + b) (c₁ * q b)) +
    (∑ b ∈ q.support, Finsupp.single (a + b) (c₂ * q b))
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by rw [add_mul, Finsupp.single_add]

lemma laurentMul_add_r (p q₁ q₂ : LaurentZ) :
    laurentMul p (q₁ + q₂) = laurentMul p q₁ + laurentMul p q₂ := by
  change (∑ a ∈ p.support, (q₁ + q₂).sum fun b d => Finsupp.single (a + b) (p a * d)) =
    (∑ a ∈ p.support, q₁.sum fun b d => Finsupp.single (a + b) (p a * d)) +
    (∑ a ∈ p.support, q₂.sum fun b d => Finsupp.single (a + b) (p a * d))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact Finsupp.sum_add_index' (fun b => by rw [mul_zero, Finsupp.single_zero])
    fun b d₁ d₂ => by rw [mul_add, Finsupp.single_add]

lemma laurentMul_comm (p q : LaurentZ) : laurentMul p q = laurentMul q p :=
  Finsupp.induction_linear p (by rw [laurentMul_zero_l, laurentMul_zero_r])
    (fun _ _ h₁ h₂ => by rw [laurentMul_add_l, laurentMul_add_r, h₁, h₂]) fun _ _ =>
    Finsupp.induction_linear q (by rw [laurentMul_zero_l, laurentMul_zero_r])
      (fun _ _ h₁ h₂ => by rw [laurentMul_add_r, laurentMul_add_l, h₁, h₂]) fun _ _ => by
      rw [laurentMul_single, laurentMul_single, add_comm, mul_comm]

lemma laurentMul_assoc (p q r : LaurentZ) :
    laurentMul (laurentMul p q) r = laurentMul p (laurentMul q r) :=
  Finsupp.induction_linear p (by simp [laurentMul_zero_l])
    (fun _ _ h₁ h₂ => by simp only [laurentMul_add_l, h₁, h₂]) fun _ _ =>
    Finsupp.induction_linear q (by simp [laurentMul_zero_l, laurentMul_zero_r])
      (fun _ _ h₁ h₂ => by simp only [laurentMul_add_l, laurentMul_add_r, h₁, h₂]) fun _ _ =>
      Finsupp.induction_linear r (by simp [laurentMul_zero_r])
        (fun _ _ h₁ h₂ => by simp only [laurentMul_add_r, h₁, h₂]) fun _ _ => by
        simp only [laurentMul_single, add_assoc, mul_assoc]

lemma laurentMul_one_l (p : LaurentZ) : laurentMul (vPow 0) p = p :=
  Finsupp.induction_linear p (laurentMul_zero_r _)
    (fun _ _ h₁ h₂ => by rw [laurentMul_add_r, h₁, h₂]) fun _ _ => by
    unfold vPow; rw [laurentMul_single, zero_add, one_mul]

noncomputable instance instCommRingLaurentZ : CommRing LaurentZ :=
  { (inferInstance : AddCommGroup LaurentZ) with
    mul := laurentMul, one := vPow 0, zero_mul := laurentMul_zero_l, mul_zero := laurentMul_zero_r,
    left_distrib := laurentMul_add_r, right_distrib := laurentMul_add_l,
    mul_assoc := laurentMul_assoc, mul_comm := laurentMul_comm, one_mul := laurentMul_one_l,
    mul_one := fun p => (laurentMul_comm p (vPow 0)).trans (laurentMul_one_l p) }

private lemma vPow_mul (m n : ℤ) : vPow m * vPow n = vPow (m + n) := by
  change laurentMul (Finsupp.single m 1) (Finsupp.single n 1) = Finsupp.single (m + n) 1
  rw [laurentMul_single, one_mul]

private lemma barLaurent_add (p q : LaurentZ) : barLaurent (p + q) = barLaurent p + barLaurent q :=
  Finsupp.sum_add_index' (fun _ => Finsupp.single_zero _) fun _ _ _ => Finsupp.single_add _ _ _

private lemma barLaurent_vPow (n : ℤ) : barLaurent (vPow n) = vPow (-n) :=
  Finsupp.sum_single_index (Finsupp.single_zero _)

private lemma barLaurent_mul (p q : LaurentZ) : barLaurent (p * q) = barLaurent p * barLaurent q :=
  Finsupp.induction_linear p (by simp [barLaurent])
    (fun _ _ h₁ h₂ => by rw [add_mul, barLaurent_add, barLaurent_add, add_mul, h₁, h₂]) fun _ _ =>
    Finsupp.induction_linear q (by simp [barLaurent])
      (fun _ _ h₁ h₂ => by rw [mul_add, barLaurent_add, barLaurent_add, mul_add, h₁, h₂])
      fun b d => by
        have hs : ∀ x y : ℤ, barLaurent (Finsupp.single x y) = Finsupp.single (-x) y := fun x y =>
          Finsupp.sum_single_index (Finsupp.single_zero (-x))
        change barLaurent (laurentMul _ _) = laurentMul (barLaurent _) (barLaurent _)
        rw [laurentMul_single, hs, hs, hs, laurentMul_single, neg_add]

/-- The generic normalized Iwahori-Hecke algebra `H(W(G_2))` over `ℤ[v, v⁻¹]`, free of rank `12`
with standard basis `stdHeckeG2 w = T̃_w = v^{-ℓ(w)} T_w`. -/
def HeckeG2 : Type := WeylG2 → LaurentZ

noncomputable instance instAddCommGroupHeckeG2 : AddCommGroup HeckeG2 :=
  inferInstanceAs (AddCommGroup (WeylG2 → LaurentZ))

noncomputable instance instModuleLaurentHeckeG2 : Module LaurentZ HeckeG2 :=
  inferInstanceAs (Module LaurentZ (WeylG2 → LaurentZ))

/-- Standard basis element `T̃_w ∈ H(W(G_2))` (`w : WeylG2`). -/
noncomputable def stdHeckeG2 (w : WeylG2) : HeckeG2 := fun y => if y = w then 1 else 0

private lemma hecke_add_apply (f g : HeckeG2) (y : WeylG2) : (f + g) y = f y + g y := rfl
private lemma hecke_zero_apply (y : WeylG2) : (0 : HeckeG2) y = 0 := rfl
private lemma hecke_smul_apply (r : LaurentZ) (f : HeckeG2) (y : WeylG2) :
    (r • f) y = r * f y := rfl

private lemma hecke_sum_apply {ι : Type*} (s : Finset ι) (F : ι → HeckeG2) (y : WeylG2) :
    (∑ i ∈ s, F i) y = ∑ i ∈ s, F i y := by
  classical
  refine Finset.induction_on s rfl fun a t ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact congrArg (F a y + ·) ih

private lemma hecke_sum_std (f : HeckeG2) : (∑ w : WeylG2, f w • stdHeckeG2 w) = f :=
  funext fun y => (hecke_sum_apply Finset.univ (fun w => f w • stdHeckeG2 w) y).trans <|
    (Finset.sum_eq_single y
      (fun w _ hw => by
        change f w * (if y = w then 1 else 0) = 0; rw [if_neg (Ne.symm hw), mul_zero])
      (fun h => False.elim (h (Finset.mem_univ y)))).trans
      (by change f y * (if y = y then 1 else 0) = f y; rw [if_pos rfl, mul_one])

lemma heckeGenLeft_add (b : Bool) (f g : HeckeG2) :
    (fun y => (f + g) (sGenG2 b * y) + if lengthG2 (sGenG2 b * y) < lengthG2 y then
      (vPow 1 - vPow (-1)) * (f + g) y else 0) =
    (fun y => f (sGenG2 b * y) + if lengthG2 (sGenG2 b * y) < lengthG2 y then
      (vPow 1 - vPow (-1)) * f y else 0) +
    (fun y => g (sGenG2 b * y) + if lengthG2 (sGenG2 b * y) < lengthG2 y then
      (vPow 1 - vPow (-1)) * g y else 0) := funext fun y => by
  change f (sGenG2 b * y) + g (sGenG2 b * y) +
      (if lengthG2 (sGenG2 b * y) < lengthG2 y
        then (vPow 1 - vPow (-1)) * (f y + g y) else 0) =
    (f (sGenG2 b * y) +
      if lengthG2 (sGenG2 b * y) < lengthG2 y
        then (vPow 1 - vPow (-1)) * f y else 0) +
    (g (sGenG2 b * y) +
      if lengthG2 (sGenG2 b * y) < lengthG2 y
        then (vPow 1 - vPow (-1)) * g y else 0)
  by_cases h : lengthG2 (sGenG2 b * y) < lengthG2 y
  · simp only [h, ↓reduceIte, mul_add]; abel
  · simp only [h, ↓reduceIte, add_zero]

lemma heckeGenLeft_smul (b : Bool) (r : LaurentZ) (f : HeckeG2) :
    (fun y => (r • f) (sGenG2 b * y) + if lengthG2 (sGenG2 b * y) < lengthG2 y then
      (vPow 1 - vPow (-1)) * (r • f) y else 0) =
    r • (fun y => f (sGenG2 b * y) + if lengthG2 (sGenG2 b * y) < lengthG2 y then
      (vPow 1 - vPow (-1)) * f y else 0) := funext fun y => by
  change r * f (sGenG2 b * y) +
      (if lengthG2 (sGenG2 b * y) < lengthG2 y then (vPow 1 - vPow (-1)) * (r * f y) else 0) =
    r * (f (sGenG2 b * y) +
      if lengthG2 (sGenG2 b * y) < lengthG2 y then (vPow 1 - vPow (-1)) * f y else 0)
  by_cases h : lengthG2 (sGenG2 b * y) < lengthG2 y
  · simp only [h, ↓reduceIte]; ring
  · simp only [h, ↓reduceIte, add_zero]

noncomputable def heckeGenLeft (b : Bool) : HeckeG2 →ₗ[LaurentZ] HeckeG2 where
  toFun f y := f (sGenG2 b * y) +
    if lengthG2 (sGenG2 b * y) < lengthG2 y then (vPow 1 - vPow (-1)) * f y else 0
  map_add' := heckeGenLeft_add b
  map_smul' := heckeGenLeft_smul b

private noncomputable def heckeGenRight (b : Bool) : HeckeG2 →ₗ[LaurentZ] HeckeG2 where
  toFun f y := f (y * sGenG2 b) +
    if lengthG2 (y * sGenG2 b) < lengthG2 y then (vPow 1 - vPow (-1)) * f y else 0
  map_add' f g := funext fun y => by
    change (f (y * sGenG2 b) + g (y * sGenG2 b)) +
        (if lengthG2 (y * sGenG2 b) < lengthG2 y
          then (vPow 1 - vPow (-1)) * (f y + g y) else 0) =
      (f (y * sGenG2 b) +
        if lengthG2 (y * sGenG2 b) < lengthG2 y
          then (vPow 1 - vPow (-1)) * f y else 0) +
      (g (y * sGenG2 b) +
        if lengthG2 (y * sGenG2 b) < lengthG2 y
          then (vPow 1 - vPow (-1)) * g y else 0)
    by_cases h : lengthG2 (y * sGenG2 b) < lengthG2 y
    · simp only [h, ↓reduceIte, mul_add]; abel
    · simp only [h, ↓reduceIte, add_zero]
  map_smul' r f := funext fun y => by
    change r * f (y * sGenG2 b) +
        (if lengthG2 (y * sGenG2 b) < lengthG2 y
          then (vPow 1 - vPow (-1)) * (r * f y) else 0) =
      r * (f (y * sGenG2 b) +
        if lengthG2 (y * sGenG2 b) < lengthG2 y then (vPow 1 - vPow (-1)) * f y else 0)
    by_cases h : lengthG2 (y * sGenG2 b) < lengthG2 y
    · simp only [h, ↓reduceIte]; ring
    · simp only [h, ↓reduceIte, add_zero]

noncomputable def heckeAltLeft : Bool → ℕ → (HeckeG2 →ₗ[LaurentZ] HeckeG2)
  | _, 0 => LinearMap.id
  | b, n + 1 => (heckeGenLeft b).comp (heckeAltLeft (!b) n)

noncomputable def heckeWordLeft : WeylG2 → (HeckeG2 →ₗ[LaurentZ] HeckeG2)
  | .one => LinearMap.id
  | .mid b k => heckeAltLeft b (k.1 + 1)
  | .w0 => heckeAltLeft false 6

private lemma heckeGen_comm (b₁ b₂ : Bool) :
    (heckeGenLeft b₁).comp (heckeGenRight b₂) = (heckeGenRight b₂).comp (heckeGenLeft b₁) := by
  refine LinearMap.ext fun f => funext fun y => ?_
  change (f (sGenG2 b₁ * y * sGenG2 b₂) +
      if lengthG2 (sGenG2 b₁ * y * sGenG2 b₂) < lengthG2 (sGenG2 b₁ * y)
      then (vPow 1 - vPow (-1)) * f (sGenG2 b₁ * y) else 0) +
      (if lengthG2 (sGenG2 b₁ * y) < lengthG2 y then (vPow 1 - vPow (-1)) *
        (f (y * sGenG2 b₂) + if lengthG2 (y * sGenG2 b₂) < lengthG2 y
          then (vPow 1 - vPow (-1)) * f y else 0) else 0) =
    (f (sGenG2 b₁ * (y * sGenG2 b₂)) +
      if lengthG2 (sGenG2 b₁ * (y * sGenG2 b₂)) < lengthG2 (y * sGenG2 b₂)
      then (vPow 1 - vPow (-1)) * f (y * sGenG2 b₂) else 0) +
      (if lengthG2 (y * sGenG2 b₂) < lengthG2 y then (vPow 1 - vPow (-1)) *
        (f (sGenG2 b₁ * y) + if lengthG2 (sGenG2 b₁ * y) < lengthG2 y
          then (vPow 1 - vPow (-1)) * f y else 0) else 0)
  rw [← mul_assoc (sGenG2 b₁) y (sGenG2 b₂)]
  have hr : ∀ (b : Bool) (u : WeylG2), u * sGenG2 b =
      match u with
      | .one => .mid b 0
      | .w0 => .mid (!b) 4
      | .mid c 0 => if c = b then .one else .mid c 1
      | .mid c 1 => if c = b then .mid c 2 else .mid c 0
      | .mid c 2 => if c = b then .mid c 1 else .mid c 3
      | .mid c 3 => if c = b then .mid c 4 else .mid c 2
      | .mid c 4 => if c = b then .mid c 3 else .w0 := fun b u => by
    cases b <;> (cases u with
      | one => rfl | w0 => rfl
      | mid c k => cases c <;> fin_cases k <;> rfl)
  have hl : ∀ (b : Bool) (u : WeylG2), sGenG2 b * u =
      match u with
      | .one => .mid b 0
      | .w0 => .mid (!b) 4
      | .mid c 0 => if c = b then .one else .mid b 1
      | .mid c 1 => if c = b then .mid (!b) 0 else .mid b 2
      | .mid c 2 => if c = b then .mid (!b) 1 else .mid b 3
      | .mid c 3 => if c = b then .mid (!b) 2 else .mid b 4
      | .mid c 4 => if c = b then .mid (!b) 3 else .w0 := fun b u => by
    cases b <;> (cases u with
      | one => rfl | w0 => rfl
      | mid c k => cases c <;> fin_cases k <;> rfl)
  simp only [hr, hl]
  cases b₁ <;> cases b₂ <;> (cases y with
    | one => dsimp [lengthG2]; try ring
    | w0 => dsimp [lengthG2]; try ring
    | mid c k => cases c <;> fin_cases k <;> (dsimp [lengthG2]; try ring))

private lemma heckeWordLeft_comm_right (w : WeylG2) (b : Bool) :
    (heckeWordLeft w).comp (heckeGenRight b) = (heckeGenRight b).comp (heckeWordLeft w) := by
  have halt : ∀ (n : ℕ) (c : Bool),
      (heckeAltLeft c n).comp (heckeGenRight b) = (heckeGenRight b).comp (heckeAltLeft c n) := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro c; unfold heckeAltLeft
      rw [LinearMap.comp_assoc, ih (!c), ← LinearMap.comp_assoc, heckeGen_comm c b,
        LinearMap.comp_assoc]
  cases w with
  | one => rfl
  | mid c k => exact halt (k.1 + 1) c
  | w0 => exact halt 6 false

private lemma sGen_mul_cancel (b : Bool) (y : WeylG2) : sGenG2 b * (sGenG2 b * y) = y := by
  rw [← mul_assoc]
  have hs : sGenG2 b * sGenG2 b = 1 := by cases b <;> rfl
  rw [hs, one_mul]

private lemma mul_sGen_cancel (b : Bool) (y : WeylG2) : y * sGenG2 b * sGenG2 b = y := by
  rw [mul_assoc]
  have hs : sGenG2 b * sGenG2 b = 1 := by cases b <;> rfl
  rw [hs, mul_one]

private lemma heckeGenLeft_std (b : Bool) (w : WeylG2) :
    heckeGenLeft b (stdHeckeG2 w) = stdHeckeG2 (sGenG2 b * w) +
      if lengthG2 (sGenG2 b * w) < lengthG2 w then (vPow 1 - vPow (-1)) • stdHeckeG2 w
      else 0 := funext fun y => by
  have he : (sGenG2 b * y = w) ↔ (y = sGenG2 b * w) :=
    ⟨fun h => by rw [← h, sGen_mul_cancel], fun h => by rw [h, sGen_mul_cancel]⟩
  have h1 : stdHeckeG2 w (sGenG2 b * y) = stdHeckeG2 (sGenG2 b * w) y := if_congr he rfl rfl
  change stdHeckeG2 w (sGenG2 b * y) +
      (if lengthG2 (sGenG2 b * y) < lengthG2 y then (vPow 1 - vPow (-1)) * stdHeckeG2 w y
       else 0) =
    stdHeckeG2 (sGenG2 b * w) y +
      (if lengthG2 (sGenG2 b * w) < lengthG2 w then (vPow 1 - vPow (-1)) • stdHeckeG2 w
       else (0 : HeckeG2)) y
  rw [h1]; congr 1
  by_cases hyw : y = w
  · subst hyw
    have hyy : stdHeckeG2 y y = 1 := if_pos rfl
    by_cases hl : lengthG2 (sGenG2 b * y) < lengthG2 y
    · rw [if_pos hl, if_pos hl, hecke_smul_apply, hyy]
    · rw [if_neg hl, if_neg hl]; rfl
  · have h2 : stdHeckeG2 w y = 0 := if_neg hyw
    by_cases hl : lengthG2 (sGenG2 b * w) < lengthG2 w
    · rw [if_pos hl, hecke_smul_apply, h2, mul_zero, ite_self]
    · rw [if_neg hl, hecke_zero_apply, h2, mul_zero, ite_self]

private lemma heckeGenRight_std (b : Bool) (w : WeylG2) :
    heckeGenRight b (stdHeckeG2 w) = stdHeckeG2 (w * sGenG2 b) +
      if lengthG2 (w * sGenG2 b) < lengthG2 w then (vPow 1 - vPow (-1)) • stdHeckeG2 w
      else 0 := funext fun y => by
  have he : (y * sGenG2 b = w) ↔ (y = w * sGenG2 b) :=
    ⟨fun h => by rw [← h, mul_sGen_cancel], fun h => by rw [h, mul_sGen_cancel]⟩
  have h1 : stdHeckeG2 w (y * sGenG2 b) = stdHeckeG2 (w * sGenG2 b) y := if_congr he rfl rfl
  change stdHeckeG2 w (y * sGenG2 b) +
      (if lengthG2 (y * sGenG2 b) < lengthG2 y then (vPow 1 - vPow (-1)) * stdHeckeG2 w y
       else 0) =
    stdHeckeG2 (w * sGenG2 b) y +
      (if lengthG2 (w * sGenG2 b) < lengthG2 w then (vPow 1 - vPow (-1)) • stdHeckeG2 w
       else (0 : HeckeG2)) y
  rw [h1]; congr 1
  by_cases hyw : y = w
  · subst hyw
    have hyy : stdHeckeG2 y y = 1 := if_pos rfl
    by_cases hl : lengthG2 (y * sGenG2 b) < lengthG2 y
    · rw [if_pos hl, if_pos hl, hecke_smul_apply, hyy]
    · rw [if_neg hl, if_neg hl]; rfl
  · have h2 : stdHeckeG2 w y = 0 := if_neg hyw
    by_cases hl : lengthG2 (w * sGenG2 b) < lengthG2 w
    · rw [if_pos hl, hecke_smul_apply, h2, mul_zero, ite_self]
    · rw [if_neg hl, hecke_zero_apply, h2, mul_zero, ite_self]

private lemma heckeGenLeft_quad (b : Bool) :
    (heckeGenLeft b).comp (heckeGenLeft b) =
      LinearMap.id + (vPow 1 - vPow (-1)) • heckeGenLeft b := by
  refine LinearMap.ext fun f => ?_
  have hf : f = ∑ w : WeylG2, f w • stdHeckeG2 w := (hecke_sum_std f).symm
  rw [hf, map_sum, map_sum]; refine Finset.sum_congr rfl fun w _ => ?_
  simp only [map_smul, LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply,
    LinearMap.id_apply, LinearMap.smul_apply]; congr 1
  have hne : lengthG2 (sGenG2 b * w) ≠ lengthG2 w := by
    cases b <;> (cases w with
      | one => intro h; cases h
      | w0 => intro h; cases h
      | mid c k => cases c <;> fin_cases k <;> (intro h; cases h))
  rw [heckeGenLeft_std]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlt' : ¬(lengthG2 w < lengthG2 (sGenG2 b * w)) := not_lt_of_gt hlt
    have hst2 : heckeGenLeft b (stdHeckeG2 (sGenG2 b * w)) = stdHeckeG2 w := by
      rw [heckeGenLeft_std, sGen_mul_cancel, if_neg hlt', add_zero]
    conv_lhs => rw [if_pos hlt, map_add, map_smul, hst2, heckeGenLeft_std, if_pos hlt]
    conv_rhs => rw [if_pos hlt]
  · rw [if_neg (not_lt_of_gt hgt), add_zero, heckeGenLeft_std, sGen_mul_cancel, if_pos hgt]

private lemma heckeWordLeft_one (w : WeylG2) :
    heckeWordLeft w (stdHeckeG2 .one) = stdHeckeG2 w := by
  have step : ∀ (b : Bool) (u v : WeylG2), sGenG2 b * u = v → lengthG2 u < lengthG2 v →
      heckeGenLeft b (stdHeckeG2 u) = stdHeckeG2 v := fun b u v he hl => by
    subst he; rw [heckeGenLeft_std, if_neg (not_lt_of_gt hl), add_zero]
  have h0 : ∀ b, heckeAltLeft b 1 (stdHeckeG2 .one) = stdHeckeG2 (.mid b 0) := fun b =>
    step b .one (.mid b 0) (by cases b <;> rfl) (by simp [lengthG2])
  have h1 : ∀ b, heckeAltLeft b 2 (stdHeckeG2 .one) = stdHeckeG2 (.mid b 1) := fun b => by
    change heckeGenLeft b (heckeAltLeft (!b) 1 _) = _; rw [h0]
    exact step b (.mid (!b) 0) (.mid b 1) (by cases b <;> rfl) (by simp [lengthG2])
  have h2 : ∀ b, heckeAltLeft b 3 (stdHeckeG2 .one) = stdHeckeG2 (.mid b 2) := fun b => by
    change heckeGenLeft b (heckeAltLeft (!b) 2 _) = _; rw [h1]
    exact step b (.mid (!b) 1) (.mid b 2) (by cases b <;> rfl) (by simp [lengthG2])
  have h3 : ∀ b, heckeAltLeft b 4 (stdHeckeG2 .one) = stdHeckeG2 (.mid b 3) := fun b => by
    change heckeGenLeft b (heckeAltLeft (!b) 3 _) = _; rw [h2]
    exact step b (.mid (!b) 2) (.mid b 3) (by cases b <;> rfl) (by simp [lengthG2])
  have h4 : ∀ b, heckeAltLeft b 5 (stdHeckeG2 .one) = stdHeckeG2 (.mid b 4) := fun b => by
    change heckeGenLeft b (heckeAltLeft (!b) 4 _) = _; rw [h3]
    exact step b (.mid (!b) 3) (.mid b 4) (by cases b <;> rfl) (by simp [lengthG2])
  cases w with
  | one => rfl
  | mid b k =>
    fin_cases k
    · exact h0 b
    · exact h1 b
    · exact h2 b
    · exact h3 b
    · exact h4 b
  | w0 =>
    change heckeGenLeft false (heckeAltLeft true 5 _) = _; rw [h4]
    exact step false (.mid true 4) .w0 rfl (by simp [lengthG2])

noncomputable def heckeEndOf (f : HeckeG2) : HeckeG2 →ₗ[LaurentZ] HeckeG2 :=
  ∑ w : WeylG2, f w • heckeWordLeft w

private lemma hecke_end_eq_of_apply_one {L₁ L₂ : HeckeG2 →ₗ[LaurentZ] HeckeG2}
    (h1 : ∀ b, L₁.comp (heckeGenRight b) = (heckeGenRight b).comp L₁)
    (h2 : ∀ b, L₂.comp (heckeGenRight b) = (heckeGenRight b).comp L₂)
    (he : L₁ (stdHeckeG2 .one) = L₂ (stdHeckeG2 .one)) : L₁ = L₂ := by
  have hstd : ∀ n : ℕ, ∀ w : WeylG2, lengthG2 w = n → L₁ (stdHeckeG2 w) = L₂ (stdHeckeG2 w) := by
    intro n; induction n with
    | zero =>
      intro w hw; have : w = .one := by cases w <;> simp [lengthG2] at hw ⊢
      subst this; exact he
    | succ n ih =>
      intro w hw
      obtain ⟨b, u, hu, hwu⟩ : ∃ b u, lengthG2 u = n ∧ u * sGenG2 b = w := by
        cases w with
        | one => simp [lengthG2] at hw
        | w0 => have : n = 5 := by simp [lengthG2] at hw; omega
                subst this; exact ⟨true, .mid false 4, rfl, rfl⟩
        | mid c k =>
          fin_cases k
          · have : n = 0 := by dsimp [lengthG2] at hw; omega
            subst this; exact ⟨c, .one, rfl, by cases c <;> rfl⟩
          · have : n = 1 := by dsimp [lengthG2] at hw; omega
            subst this; exact ⟨!c, .mid c 0, rfl, by cases c <;> rfl⟩
          · have : n = 2 := by dsimp [lengthG2] at hw; omega
            subst this; exact ⟨c, .mid c 1, rfl, by cases c <;> rfl⟩
          · have : n = 3 := by dsimp [lengthG2] at hw; omega
            subst this; exact ⟨!c, .mid c 2, rfl, by cases c <;> rfl⟩
          · have : n = 4 := by dsimp [lengthG2] at hw; omega
            subst this; exact ⟨c, .mid c 3, rfl, by cases c <;> rfl⟩
      have hr : heckeGenRight b (stdHeckeG2 u) = stdHeckeG2 w := by
        rw [heckeGenRight_std, hwu, if_neg (by omega), add_zero]
      have c1 : L₁ (heckeGenRight b (stdHeckeG2 u)) = heckeGenRight b (L₁ (stdHeckeG2 u)) :=
        LinearMap.congr_fun (h1 b) (stdHeckeG2 u)
      have c2 : L₂ (heckeGenRight b (stdHeckeG2 u)) = heckeGenRight b (L₂ (stdHeckeG2 u)) :=
        LinearMap.congr_fun (h2 b) (stdHeckeG2 u)
      rw [← hr, c1, c2, ih u hu]
  refine LinearMap.ext fun f => ?_
  have hf : f = ∑ w : WeylG2, f w • stdHeckeG2 w := (hecke_sum_std f).symm
  rw [hf, map_sum, map_sum]
  exact Finset.sum_congr rfl fun w _ => by rw [map_smul, map_smul, hstd _ w rfl]

lemma heckeEndOf_apply_one (f : HeckeG2) : heckeEndOf f (stdHeckeG2 .one) = f := by
  unfold heckeEndOf; simp only [LinearMap.sum_apply, LinearMap.smul_apply, heckeWordLeft_one]
  exact hecke_sum_std f

private lemma heckeEndOf_comm_right (f : HeckeG2) (b : Bool) :
    (heckeEndOf f).comp (heckeGenRight b) = (heckeGenRight b).comp (heckeEndOf f) := by
  unfold heckeEndOf; refine LinearMap.ext fun g => ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    map_sum, map_smul]
  exact Finset.sum_congr rfl fun w _ =>
    congrArg (f w • ·) (LinearMap.congr_fun (heckeWordLeft_comm_right w b) g)

lemma hecke_mul_assoc (f g h : HeckeG2) :
    heckeEndOf (heckeEndOf f g) h = heckeEndOf f (heckeEndOf g h) := by
  have heq : heckeEndOf (heckeEndOf f g) = (heckeEndOf f).comp (heckeEndOf g) :=
    hecke_end_eq_of_apply_one (heckeEndOf_comm_right _)
      (fun b => by rw [LinearMap.comp_assoc, heckeEndOf_comm_right, ← LinearMap.comp_assoc,
        heckeEndOf_comm_right, LinearMap.comp_assoc])
      (by rw [heckeEndOf_apply_one, LinearMap.coe_comp, Function.comp_apply, heckeEndOf_apply_one])
  exact LinearMap.congr_fun heq h

lemma hecke_one_mul (f : HeckeG2) : heckeEndOf (stdHeckeG2 .one) f = f := by
  have heq : heckeEndOf (stdHeckeG2 .one) = LinearMap.id :=
    hecke_end_eq_of_apply_one (heckeEndOf_comm_right _) (fun _ => rfl) (heckeEndOf_apply_one _)
  exact LinearMap.congr_fun heq f

lemma hecke_add_mul (f₁ f₂ g : HeckeG2) :
    heckeEndOf (f₁ + f₂) g = heckeEndOf f₁ g + heckeEndOf f₂ g := by
  unfold heckeEndOf; simp only [LinearMap.sum_apply, LinearMap.smul_apply,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun w _ => add_smul (f₁ w) (f₂ w) _

lemma hecke_zero_mul (g : HeckeG2) : heckeEndOf 0 g = 0 := by
  unfold heckeEndOf; simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  exact Finset.sum_eq_zero fun _ _ => zero_smul _ _

noncomputable instance instRingHeckeG2 : Ring HeckeG2 :=
  { instAddCommGroupHeckeG2 with
    mul := fun f g => heckeEndOf f g, one := stdHeckeG2 .one, one_mul := hecke_one_mul,
    mul_one := heckeEndOf_apply_one, mul_assoc := hecke_mul_assoc,
    left_distrib := fun f g₁ g₂ => map_add (heckeEndOf f) g₁ g₂, right_distrib := hecke_add_mul,
    zero_mul := hecke_zero_mul, mul_zero := fun f => map_zero (heckeEndOf f) }

private lemma hecke_smul_mul (r : LaurentZ) (f g : HeckeG2) : (r • f) * g = r • (f * g) := by
  change heckeEndOf (r • f) g = r • heckeEndOf f g
  unfold heckeEndOf; simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun w _ => mul_smul r (f w) _

private lemma heckeGenLeft_eq_mul (b : Bool) (f : HeckeG2) :
    stdHeckeG2 (sGenG2 b) * f = heckeGenLeft b f :=
  LinearMap.congr_fun (hecke_end_eq_of_apply_one (heckeEndOf_comm_right _) (heckeGen_comm b)
    ((heckeEndOf_apply_one _).trans (heckeWordLeft_one (sGenG2 b)).symm)) f

/-- Quadratic relations `(T̃_{s_i} - v)(T̃_{s_i} + v⁻¹) = 0` (`i = 1, 2`) and hexagonal braid
relation `(T̃_{s_1} T̃_{s_2})³ = (T̃_{s_2} T̃_{s_1})³ = T̃_{w_0}` in `H(W(G_2))`. -/
theorem heckeG2_quadratic_and_braid :
    (∀ b : Bool,
      (stdHeckeG2 (sGenG2 b) - vPow 1 • (1 : HeckeG2)) *
        (stdHeckeG2 (sGenG2 b) + vPow (-1) • (1 : HeckeG2)) = 0) ∧
    (stdHeckeG2 (sGenG2 false) * stdHeckeG2 (sGenG2 true)) ^ 3 = stdHeckeG2 .w0 ∧
    (stdHeckeG2 (sGenG2 true) * stdHeckeG2 (sGenG2 false)) ^ 3 = stdHeckeG2 .w0 := by
  have step : ∀ (b : Bool) (u v : WeylG2), sGenG2 b * u = v → lengthG2 u < lengthG2 v →
      stdHeckeG2 (sGenG2 b) * stdHeckeG2 u = stdHeckeG2 v := fun b u v he hl => by
    subst he; rw [heckeGenLeft_eq_mul, heckeGenLeft_std, if_neg (not_lt_of_gt hl), add_zero]
  refine ⟨fun b => ?_, ?_, ?_⟩
  · have hs1 : heckeGenLeft b (1 : HeckeG2) = stdHeckeG2 (sGenG2 b) :=
      (heckeGenLeft_eq_mul b 1).symm.trans (mul_one _)
    have hs2 : stdHeckeG2 (sGenG2 b) * stdHeckeG2 (sGenG2 b) =
        1 + (vPow 1 - vPow (-1)) • stdHeckeG2 (sGenG2 b) := by
      rw [heckeGenLeft_eq_mul, ← hs1]; exact LinearMap.congr_fun (heckeGenLeft_quad b) 1
    have hv : vPow 1 * vPow (-1) = (1 : LaurentZ) := by rw [vPow_mul]; rfl
    have hsm : ∀ (r : LaurentZ) (f : HeckeG2), f * (r • (1 : HeckeG2)) = r • f := fun r f => by
      change heckeEndOf f (r • stdHeckeG2 .one) = r • f; rw [map_smul, heckeEndOf_apply_one]
    rw [sub_mul, mul_add, mul_add, hecke_smul_mul, hecke_smul_mul, one_mul, hsm, hsm, hs2,
      smul_smul, hv, one_smul, sub_smul]; abel
  · rw [pow_succ, pow_succ, pow_one]; simp only [mul_assoc]
    rw [step false (sGenG2 true) (.mid false 1) rfl (by simp [sGenG2, lengthG2]),
      step true (.mid false 1) (.mid true 2) rfl (by simp [lengthG2]),
      step false (.mid true 2) (.mid false 3) rfl (by simp [lengthG2]),
      step true (.mid false 3) (.mid true 4) rfl (by simp [lengthG2]),
      step false (.mid true 4) .w0 rfl (by simp [lengthG2])]
  · rw [pow_succ, pow_succ, pow_one]; simp only [mul_assoc]
    rw [step true (sGenG2 false) (.mid true 1) rfl (by simp [sGenG2, lengthG2]),
      step false (.mid true 1) (.mid false 2) rfl (by simp [lengthG2]),
      step true (.mid false 2) (.mid true 3) rfl (by simp [lengthG2]),
      step false (.mid true 3) (.mid false 4) rfl (by simp [lengthG2]),
      step true (.mid false 4) .w0 rfl (by simp [lengthG2])]

/-- Kazhdan-Lusztig canonical basis element `c_w = ∑_{y ≤ w} v^{ℓ(y) - ℓ(w)} T̃_y ∈ H(W(G_2))`. -/
noncomputable def klBasisG2 (w : WeylG2) : HeckeG2 :=
  fun y => if y = w ∨ lengthG2 y < lengthG2 w then
    vPow ((lengthG2 y : ℤ) - (lengthG2 w : ℤ)) else 0

noncomputable def barAltG2 : Bool → ℕ → HeckeG2
  | _, 0 => stdHeckeG2 .one
  | b, n + 1 => heckeGenLeft b (barAltG2 (!b) n) - (vPow 1 - vPow (-1)) • barAltG2 (!b) n

/-- Kazhdan-Lusztig bar involution on `H(W(G_2))` (`v ↦ v⁻¹`, `T̃_{s_i} ↦ T̃_{s_i}⁻¹`). -/
noncomputable def barHeckeG2 (f : HeckeG2) : HeckeG2 :=
  ∑ w : WeylG2, barLaurent (f w) •
    match w with
    | .one => stdHeckeG2 .one
    | .mid b k => barAltG2 b (k.1 + 1)
    | .w0 => barAltG2 false 6

private lemma sGenG2_mul_eq (b : Bool) : ∀ w : WeylG2, sGenG2 b * w =
    match w with
    | .one => .mid b 0
    | .w0 => .mid (!b) 4
    | .mid c 0 => if c = b then .one else .mid b 1
    | .mid c 1 => if c = b then .mid (!b) 0 else .mid b 2
    | .mid c 2 => if c = b then .mid (!b) 1 else .mid b 3
    | .mid c 3 => if c = b then .mid (!b) 2 else .mid b 4
    | .mid c 4 => if c = b then .mid (!b) 3 else .w0 := fun w => by
  cases b <;> (cases w with
    | one => rfl
    | w0 => rfl
    | mid c k => cases c <;> fin_cases k <;> rfl)

private lemma klBasisG2_sGen_mul (b : Bool) (w : WeylG2) :
    klBasisG2 (sGenG2 b) * klBasisG2 w =
      match w with
      | .one => klBasisG2 (sGenG2 b)
      | .w0 => (vPow 1 + vPow (-1)) • klBasisG2 .w0
      | .mid c k =>
          if c = b then (vPow 1 + vPow (-1)) • klBasisG2 (.mid b k)
          else match k with
            | 0 => klBasisG2 (.mid b 1)
            | 1 => klBasisG2 (.mid b 2) + klBasisG2 (.mid b 0)
            | 2 => klBasisG2 (.mid b 3) + klBasisG2 (.mid b 1)
            | 3 => klBasisG2 (.mid b 4) + klBasisG2 (.mid b 2)
            | 4 => klBasisG2 .w0 + klBasisG2 (.mid b 3) := by
  have h1e : (1 : HeckeG2) = stdHeckeG2 .one := rfl
  have hcs : klBasisG2 (sGenG2 b) = stdHeckeG2 (sGenG2 b) + vPow (-1) • (1 : HeckeG2) := by
    funext y; rw [h1e, hecke_add_apply, hecke_smul_apply]
    cases b <;> (cases y with
      | one => simp [klBasisG2, sGenG2, stdHeckeG2, lengthG2]
      | w0 => simp [klBasisG2, sGenG2, stdHeckeG2, lengthG2]
      | mid c k => cases c <;> fin_cases k <;>
          simp [klBasisG2, sGenG2, stdHeckeG2, lengthG2, show (1 : LaurentZ) = vPow 0 from rfl])
  have hstep : ∀ g : HeckeG2, klBasisG2 (sGenG2 b) * g = fun y => g (sGenG2 b * y) +
      (if lengthG2 (sGenG2 b * y) < lengthG2 y then vPow 1 else vPow (-1)) * g y := fun g => by
    rw [hcs, add_mul, heckeGenLeft_eq_mul, hecke_smul_mul, one_mul]; funext y
    change (g (sGenG2 b * y) + if lengthG2 (sGenG2 b * y) < lengthG2 y then
      (vPow 1 - vPow (-1)) * g y else 0) + vPow (-1) * g y = _
    by_cases h : lengthG2 (sGenG2 b * y) < lengthG2 y
    · simp only [h, ↓reduceIte, sub_mul]; abel
    · simp only [h, ↓reduceIte, add_zero]
  have hkl : ∀ u z : WeylG2, klBasisG2 u z =
      if z = u ∨ lengthG2 z < lengthG2 u then vPow ((lengthG2 z : ℤ) - (lengthG2 u : ℤ))
      else 0 := fun _ _ => rfl
  have hsmv : ∀ (p q : LaurentZ) (u z : WeylG2),
      ((p + q) • klBasisG2 u) z = p * klBasisG2 u z + q * klBasisG2 u z :=
    fun p q u z => add_mul p q (klBasisG2 u z)
  have hadv : ∀ (u₁ u₂ z : WeylG2),
      (klBasisG2 u₁ + klBasisG2 u₂) z = klBasisG2 u₁ z + klBasisG2 u₂ z := fun _ _ _ => rfl
  rw [hstep]; funext y; rw [sGenG2_mul_eq b y]
  cases w with
  | one =>
    cases b <;> (cases y with
      | one => dsimp [sGenG2]; simp [hkl, lengthG2, vPow_mul]
      | w0 => dsimp [sGenG2]; simp [hkl, lengthG2]
      | mid d j => cases d <;> fin_cases j <;> (dsimp [sGenG2]; simp [hkl, lengthG2]))
  | w0 =>
    have haddc : ∀ p q : LaurentZ, p + q = q + p := add_comm
    dsimp only; rw [hsmv]
    cases b <;> (cases y with
      | one => dsimp; simp [hkl, lengthG2, vPow_mul]
      | w0 =>
        dsimp; simp only [hkl, lengthG2, reduceCtorEq]; norm_num
        simp only [vPow_mul]; norm_num; exact haddc _ _
      | mid d j => cases d <;> fin_cases j <;>
          (dsimp; simp only [hkl, lengthG2, reduceCtorEq, Fin.isValue,
             Fin.val_zero, Fin.val_one, show (2 : Fin 5).1 = 2 from rfl,
             show (3 : Fin 5).1 = 3 from rfl, show (4 : Fin 5).1 = 4 from rfl]
           norm_num
           try simp only [vPow_mul]
           try norm_num
           try abel))
  | mid c k =>
    cases b <;> cases c <;> fin_cases k <;> dsimp <;>
      (cases y with
        | one =>
          dsimp; simp only [hsmv, hadv, hkl, lengthG2, reduceCtorEq, Fin.isValue,
            Fin.val_zero, Fin.val_one, show (2 : Fin 5).1 = 2 from rfl,
            show (3 : Fin 5).1 = 3 from rfl, show (4 : Fin 5).1 = 4 from rfl]
          norm_num
          try simp only [vPow_mul]
          try norm_num
          try abel
        | w0 => dsimp; simp [hsmv, hadv, hkl, lengthG2]
        | mid d j => cases d <;> fin_cases j <;>
            (dsimp; simp only [hsmv, hadv, hkl, lengthG2, reduceCtorEq, WeylG2.mid.injEq,
               Fin.isValue, Fin.val_zero, Fin.val_one, show (2 : Fin 5).1 = 2 from rfl,
               show (3 : Fin 5).1 = 3 from rfl, show (4 : Fin 5).1 = 4 from rfl,
               show ∀ (x y : Fin 5), (x = y) ↔ (x.1 = y.1) from fun _ _ => Fin.ext_iff]
             norm_num
             try simp only [vPow_mul]
             try norm_num
             try abel))

/-- Unique Kazhdan-Lusztig characterization of `klBasisG2 w` (`c_w`, `w ∈ W(G_2)`):
`c_w` is bar-invariant (`barHeckeG2 c_w = c_w`), monic at `T̃_w`, and every other nonzero term
`c_w(y)` (`y ≠ w`) satisfies `ℓ(y) < ℓ(w)` and lies in `v⁻¹ ℤ[v⁻¹]`. -/
private lemma barAltG2_six_eq : barAltG2 false 6 = barAltG2 true 6 := by
  let invGen (d : Bool) : HeckeG2 := stdHeckeG2 (sGenG2 d) - (vPow 1 - vPow (-1)) • (1 : HeckeG2)
  have hs : ∀ (d : Bool) (n : ℕ), barAltG2 d (n + 1) = invGen d * barAltG2 (!d) n := fun d n => by
    change heckeGenLeft d (barAltG2 (!d) n) - (vPow 1 - vPow (-1)) • barAltG2 (!d) n = _
    rw [sub_mul, heckeGenLeft_eq_mul, hecke_smul_mul, one_mul]
  have hz : ∀ d, barAltG2 d 0 = (1 : HeckeG2) := fun _ => rfl
  have hb6 : ∀ d, barAltG2 d 6 = (invGen d * invGen (!d)) ^ 3 := fun d => by
    rw [hs, hs, hs, hs, hs, hs, hz, pow_succ, pow_succ, pow_one]
    simp only [Bool.not_not, mul_assoc, mul_one]
  have hsm : ∀ (r : LaurentZ) (q : HeckeG2), q * (r • (1 : HeckeG2)) = r • q := fun r q => by
    change heckeEndOf q (r • stdHeckeG2 .one) = r • q; rw [map_smul, heckeEndOf_apply_one]
  have hlinv : ∀ d, stdHeckeG2 (sGenG2 d) * invGen d = 1 := fun d => by
    have hq := heckeG2_quadratic_and_braid.1 d
    have hv : vPow 1 * vPow (-1) = 1 := by rw [vPow_mul]; rfl
    rw [sub_mul, mul_add, mul_add, hecke_smul_mul, hecke_smul_mul, hsm, hsm,
      one_mul, smul_smul, hv, one_smul] at hq
    dsimp only [invGen]; rw [mul_sub, hsm, sub_smul]
    exact eq_of_sub_eq_zero (by
      have he : stdHeckeG2 (sGenG2 d) * stdHeckeG2 (sGenG2 d) -
          (vPow 1 • stdHeckeG2 (sGenG2 d) - vPow (-1) • stdHeckeG2 (sGenG2 d)) - 1 =
        stdHeckeG2 (sGenG2 d) * stdHeckeG2 (sGenG2 d) + vPow (-1) • stdHeckeG2 (sGenG2 d) -
          (vPow 1 • stdHeckeG2 (sGenG2 d) + 1) := by abel
      rw [he, hq])
  have hrinv : ∀ d, invGen d * stdHeckeG2 (sGenG2 d) = 1 := fun d => by
    dsimp only [invGen]; rw [sub_mul, hecke_smul_mul, one_mul]
    have h := hlinv d; dsimp only [invGen] at h; rwa [mul_sub, hsm] at h
  have hpow3 : ∀ a b : HeckeG2, a * b = 1 → a ^ 3 * b ^ 3 = 1 := fun a b hab => by
    have hst : ∀ x, x * a * b = x := fun x => by rw [mul_assoc, hab, mul_one]
    rw [pow_succ, pow_succ, pow_one, pow_succ, pow_succ, pow_one]
    calc a * a * a * (b * b * b) = a * a * a * b * b * b := by simp only [mul_assoc]
      _ = 1 := by rw [hst, hst, hab]
  have hwR : stdHeckeG2 .w0 * (invGen false * invGen true) ^ 3 = 1 := by
    rw [← heckeG2_quadratic_and_braid.2.2]; refine hpow3 _ _ ?_
    calc stdHeckeG2 (sGenG2 true) * stdHeckeG2 (sGenG2 false) * (invGen false * invGen true) =
        stdHeckeG2 (sGenG2 true) * (stdHeckeG2 (sGenG2 false) * invGen false) * invGen true := by
          simp only [mul_assoc]
      _ = 1 := by rw [hlinv false, mul_one, hlinv true]
  have hwL : (invGen true * invGen false) ^ 3 * stdHeckeG2 .w0 = 1 := by
    rw [← heckeG2_quadratic_and_braid.2.1]; refine hpow3 _ _ ?_
    calc invGen true * invGen false * (stdHeckeG2 (sGenG2 false) * stdHeckeG2 (sGenG2 true)) =
        invGen true * (invGen false * stdHeckeG2 (sGenG2 false)) * stdHeckeG2 (sGenG2 true) := by
          simp only [mul_assoc]
      _ = 1 := by rw [hrinv false, mul_one, hrinv true]
  rw [hb6 false, hb6 true]
  calc (invGen false * invGen true) ^ 3 = 1 * (invGen false * invGen true) ^ 3 := (one_mul _).symm
    _ = (invGen true * invGen false) ^ 3 * stdHeckeG2 .w0 * (invGen false * invGen true) ^ 3 := by
          rw [hwL]
    _ = (invGen true * invGen false) ^ 3 *
          (stdHeckeG2 .w0 * (invGen false * invGen true) ^ 3) := by rw [mul_assoc]
    _ = (invGen true * invGen false) ^ 3 := by rw [hwR, mul_one]

private lemma barHeckeG2_std (u : WeylG2) : barHeckeG2 (stdHeckeG2 u) =
    match u with
    | .one => stdHeckeG2 .one
    | .mid c k => barAltG2 c (k.1 + 1)
    | .w0 => barAltG2 false 6 := by
  unfold barHeckeG2; rw [Finset.sum_eq_single u]
  · have h1 : barLaurent (stdHeckeG2 u u) = 1 := by
      have huu : stdHeckeG2 u u = vPow 0 := if_pos rfl
      rw [huu, barLaurent_vPow, neg_zero]; rfl
    rw [h1, one_smul]
  · intro z _ hz
    have h0 : barLaurent (stdHeckeG2 u z) = 0 := by
      have huz : stdHeckeG2 u z = 0 := if_neg hz
      rw [huz]; exact Finsupp.sum_zero_index
    rw [h0, zero_smul]
  · intro h; exact False.elim (h (Finset.mem_univ u))

theorem klBasisG2_bar_and_degree (w : WeylG2) :
    barHeckeG2 (klBasisG2 w) = klBasisG2 w ∧
    klBasisG2 w w = 1 ∧
    (∀ (y : WeylG2) (n : ℤ), y ≠ w → klBasisG2 w y n ≠ 0 → lengthG2 y < lengthG2 w ∧ n < 0) := by
  have hba : ∀ f g, barHeckeG2 (f + g) = barHeckeG2 f + barHeckeG2 g := fun f g => by
    unfold barHeckeG2; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => by
      change barLaurent (f u + g u) • _ = _; rw [barLaurent_add, add_smul]
  have hbs : ∀ (r : LaurentZ) (f : HeckeG2),
      barHeckeG2 (r • f) = barLaurent r • barHeckeG2 f := fun r f => by
    unfold barHeckeG2; rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun u _ => by
      change barLaurent (r * f u) • _ = _; rw [barLaurent_mul, mul_smul]
  have hcs : ∀ b, klBasisG2 (sGenG2 b) = stdHeckeG2 (sGenG2 b) + vPow (-1) • (1 : HeckeG2) :=
    fun b => funext fun y => by
      have h1e : (1 : HeckeG2) = stdHeckeG2 .one := rfl
      rw [h1e, hecke_add_apply, hecke_smul_apply]
      cases b <;> (cases y with
        | one => simp [klBasisG2, sGenG2, stdHeckeG2, lengthG2]
        | w0 => simp [klBasisG2, sGenG2, stdHeckeG2, lengthG2]
        | mid c k => cases c <;> fin_cases k <;>
            simp [klBasisG2, sGenG2, stdHeckeG2, lengthG2, show (1 : LaurentZ) = vPow 0 from rfl])
  have hbs_mul : ∀ (b : Bool) (f : HeckeG2),
      barHeckeG2 (klBasisG2 (sGenG2 b) * f) = klBasisG2 (sGenG2 b) * barHeckeG2 f := fun b f => by
    have hup : ∀ x : WeylG2, lengthG2 x < lengthG2 (sGenG2 b * x) →
        barHeckeG2 (stdHeckeG2 (sGenG2 b * x)) = heckeGenLeft b (barHeckeG2 (stdHeckeG2 x)) -
          (vPow 1 - vPow (-1)) • barHeckeG2 (stdHeckeG2 x) := fun x hx => by
      have stepMid : ∀ (c : Bool) (n : ℕ) (u v : WeylG2),
          barHeckeG2 (stdHeckeG2 v) = barAltG2 c (n + 1) →
          barHeckeG2 (stdHeckeG2 u) = barAltG2 (!c) n →
          barHeckeG2 (stdHeckeG2 v) = heckeGenLeft c (barHeckeG2 (stdHeckeG2 u)) -
            (vPow 1 - vPow (-1)) • barHeckeG2 (stdHeckeG2 u) := fun c n u v hv hu => by
        rw [hv, hu]; rfl
      rw [sGenG2_mul_eq b x] at hx ⊢
      cases x with
      | one => exact stepMid b 0 _ _ (barHeckeG2_std _) (barHeckeG2_std _)
      | w0 => cases b <;> exact False.elim ((by omega : ¬(6 < 5)) hx)
      | mid c k =>
        by_cases hcb : c = b
        · subst hcb; fin_cases k <;> (simp only [↓reduceIte, lengthG2] at hx; omega)
        · have hcnb : c = !b := by cases b <;> cases c <;> first | exact False.elim (hcb rfl) | rfl
          subst hcnb
          fin_cases k
          · simpa only [hcb, ↓reduceIte] using stepMid b 1 _ _ (barHeckeG2_std _) (barHeckeG2_std _)
          · simpa only [hcb, ↓reduceIte] using stepMid b 2 _ _ (barHeckeG2_std _) (barHeckeG2_std _)
          · simpa only [hcb, ↓reduceIte] using stepMid b 3 _ _ (barHeckeG2_std _) (barHeckeG2_std _)
          · simpa only [hcb, ↓reduceIte] using stepMid b 4 _ _ (barHeckeG2_std _) (barHeckeG2_std _)
          · cases b
            · exact stepMid false 5 _ _ (barHeckeG2_std _) (barHeckeG2_std _)
            · dsimp; rw [barHeckeG2_std, barHeckeG2_std, barAltG2_six_eq]; rfl
    have hword : ∀ u : WeylG2, barHeckeG2 (heckeGenLeft b (stdHeckeG2 u)) =
        heckeGenLeft b (barHeckeG2 (stdHeckeG2 u)) -
          (vPow 1 - vPow (-1)) • barHeckeG2 (stdHeckeG2 u) := fun u => by
      have hne : lengthG2 (sGenG2 b * u) ≠ lengthG2 u := by
        cases b <;> (cases u with
          | one => intro h; cases h
          | w0 => intro h; cases h
          | mid c k => cases c <;> fin_cases k <;> (intro h; cases h))
      rw [heckeGenLeft_std]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hup' := hup (sGenG2 b * u) (by rwa [sGen_mul_cancel])
        rw [sGen_mul_cancel] at hup'
        have hbq : barLaurent (vPow 1 - vPow (-1)) = -(vPow 1 - vPow (-1)) := by
          have ht := barLaurent_add (vPow 1 - vPow (-1)) (vPow (-1))
          rw [sub_add_cancel, barLaurent_vPow, barLaurent_vPow, neg_neg] at ht
          exact (eq_sub_of_add_eq ht.symm).trans (by abel)
        have hqd : heckeGenLeft b (heckeGenLeft b (barHeckeG2 (stdHeckeG2 (sGenG2 b * u)))) =
            barHeckeG2 (stdHeckeG2 (sGenG2 b * u)) +
              (vPow 1 - vPow (-1)) • heckeGenLeft b (barHeckeG2 (stdHeckeG2 (sGenG2 b * u))) :=
          LinearMap.congr_fun (heckeGenLeft_quad b) _
        rw [if_pos hlt, hba, hbs, hup', hbq, map_sub, map_smul, hqd]
        simp only [sub_smul, neg_smul, smul_sub]; abel
      · rw [if_neg (not_lt_of_gt hgt), add_zero]; exact hup u hgt
    have hf : f = ∑ u : WeylG2, f u • stdHeckeG2 u := (hecke_sum_std f).symm
    let barAddHom : HeckeG2 →+ HeckeG2 :=
      { toFun := barHeckeG2, map_add' := hba,
        map_zero' := by
          unfold barHeckeG2; refine Finset.sum_eq_zero fun u _ => ?_
          have h0 : barLaurent ((0 : HeckeG2) u) = 0 := Finsupp.sum_zero_index
          rw [h0, zero_smul] }
    have hsb : ∀ g : WeylG2 → HeckeG2, barHeckeG2 (∑ u, g u) = ∑ u, barHeckeG2 (g u) := fun g =>
      map_sum barAddHom g Finset.univ
    rw [hcs b, add_mul, heckeGenLeft_eq_mul, hecke_smul_mul, one_mul, hba, hbs, barLaurent_vPow,
      neg_neg, add_mul, heckeGenLeft_eq_mul, hecke_smul_mul, one_mul]
    suffices barHeckeG2 (heckeGenLeft b f) =
        heckeGenLeft b (barHeckeG2 f) - (vPow 1 - vPow (-1)) • barHeckeG2 f by
      rw [this, sub_smul]; abel
    conv_lhs => rw [hf, map_sum]
    conv_rhs => rw [hf]
    rw [hsb, hsb, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ => by
      rw [map_smul, hbs, hbs, hword u, map_smul, smul_sub, smul_comm]
  have hsub : ∀ {x y}, barHeckeG2 (x + y) = x + y → barHeckeG2 y = y → barHeckeG2 x = x :=
    fun hxy hy => add_right_cancel (by rwa [hba, hy] at hxy)
  have h1 : barHeckeG2 (klBasisG2 .one) = klBasisG2 .one := by
    have he : klBasisG2 .one = stdHeckeG2 .one := funext fun y => by
      cases y with
      | one => rfl | w0 => rfl
      | mid c k => cases c <;> fin_cases k <;> rfl
    rw [he, barHeckeG2_std]
  have hm0 : ∀ b, barHeckeG2 (klBasisG2 (.mid b 0)) = klBasisG2 (.mid b 0) := fun b => by
    have := hbs_mul b (klBasisG2 .one)
    rw [h1, klBasisG2_sGen_mul] at this; exact this
  have hm1 : ∀ b, barHeckeG2 (klBasisG2 (.mid b 1)) = klBasisG2 (.mid b 1) := fun b => by
    simpa [hm0, klBasisG2_sGen_mul] using hbs_mul b (klBasisG2 (.mid (!b) 0))
  have hm2 : ∀ b, barHeckeG2 (klBasisG2 (.mid b 2)) = klBasisG2 (.mid b 2) := fun b =>
    hsub (by simpa [hm1, klBasisG2_sGen_mul] using hbs_mul b (klBasisG2 (.mid (!b) 1))) (hm0 b)
  have hm3 : ∀ b, barHeckeG2 (klBasisG2 (.mid b 3)) = klBasisG2 (.mid b 3) := fun b =>
    hsub (by simpa [hm2, klBasisG2_sGen_mul] using hbs_mul b (klBasisG2 (.mid (!b) 2))) (hm1 b)
  have hm4 : ∀ b, barHeckeG2 (klBasisG2 (.mid b 4)) = klBasisG2 (.mid b 4) := fun b =>
    hsub (by simpa [hm3, klBasisG2_sGen_mul] using hbs_mul b (klBasisG2 (.mid (!b) 3))) (hm2 b)
  have hw0 : barHeckeG2 (klBasisG2 .w0) = klBasisG2 .w0 :=
    hsub (by simpa [hm4, klBasisG2_sGen_mul] using hbs_mul false (klBasisG2 (.mid true 4)))
      (hm3 false)
  refine ⟨by cases w with
      | one => exact h1 | w0 => exact hw0
      | mid b k => fin_cases k; exacts [hm0 b, hm1 b, hm2 b, hm3 b, hm4 b],
    by simp [klBasisG2, show (1 : LaurentZ) = vPow 0 from rfl], fun y n hy hn => ?_⟩
  simp only [klBasisG2, hy, false_or] at hn
  by_cases hl : lengthG2 y < lengthG2 w
  · rw [if_pos hl] at hn; refine ⟨hl, ?_⟩
    have : n = (lengthG2 y : ℤ) - (lengthG2 w : ℤ) := by
      by_contra hne; exact hn (Finsupp.single_eq_of_ne hne)
    omega
  · simp [hl] at hn

/-- Lusztig's `a`-function `a : W(G_2) → ℕ` (`0` on `1`, `1` on the middle cell, `6` on `w₀`). -/
def aFnG2 : WeylG2 → ℕ
  | .one => 0
  | .mid _ _ => 1
  | .w0 => 6

/-- Right descent generator of `mid b k` (`b` if `k` is even, `!b` if `k` is odd). -/
def endGenG2 (b : Bool) (k : Fin 5) : Bool := if k.1 % 2 = 0 then b else !b

/-- Truncated `sl_2` Clebsch-Gordan fusion rule on `Fin 5` (lengths `1..5`, level `4`). -/
def verlindeG2 (k q r : Fin 5) : Bool :=
  (k.1 ≤ q.1 + r.1) && (q.1 ≤ k.1 + r.1) && (r.1 ≤ k.1 + q.1) &&
    (k.1 + q.1 + r.1 ≤ 8) && ((k.1 + q.1 + r.1) % 2 == 0)

/-- Lusztig's nonnegative-integer asymptotic structure constants `γ_{x, y, z⁻¹} ∈ ℕ` for `W(G_2)`
(coefficient of `v^{a(z)}` in `h_{x, y, z}` where `c_x * c_y = ∑_z h_{x, y, z} c_z`). -/
def gammaG2 : WeylG2 → WeylG2 → WeylG2 → ℕ
  | .one, .one, .one => 1
  | .w0, .w0, .w0 => 1
  | .mid b k, .mid j q, .mid c r =>
      if c = b ∧ j = endGenG2 b k ∧ verlindeG2 k q r = true then 1 else 0
  | _, _, _ => 0

/-- **Exact Kazhdan-Lusztig Structure Constants, `a`-Function, `γ`-Function, and Distinguished
Involutions of `H(W(G_2))`.** -/
private lemma klBasisG2_w0_mul_std (b : Bool) :
    klBasisG2 .w0 * stdHeckeG2 (sGenG2 b) = vPow 1 • klBasisG2 .w0 := by
  have hr1 : stdHeckeG2 (sGenG2 b) = heckeGenRight b (stdHeckeG2 .one) := by
    have h1m : WeylG2.one * sGenG2 b = sGenG2 b := one_mul _
    have hnl : ¬(lengthG2 (sGenG2 b) < lengthG2 .one) := Nat.not_lt_zero _
    rw [heckeGenRight_std, h1m, if_neg hnl, add_zero]
  have hc : klBasisG2 .w0 * stdHeckeG2 (sGenG2 b) = heckeGenRight b (klBasisG2 .w0) := by
    have hcm := LinearMap.congr_fun (heckeEndOf_comm_right (klBasisG2 .w0) b) (stdHeckeG2 .one)
    change heckeEndOf (klBasisG2 .w0) (stdHeckeG2 (sGenG2 b)) = _
    rw [hr1]; exact hcm.trans (congrArg (heckeGenRight b) (heckeEndOf_apply_one _))
  have hkw : ∀ z : WeylG2, klBasisG2 .w0 z = vPow ((lengthG2 z : ℤ) - 6) := fun z =>
    if_pos (by cases z with
      | one => exact Or.inr (by dsimp [lengthG2]; omega)
      | w0 => exact Or.inl rfl
      | mid _ k => exact Or.inr (by dsimp [lengthG2]; omega))
  rw [hc]; refine funext fun y => ?_
  change klBasisG2 .w0 (y * sGenG2 b) +
      (if lengthG2 (y * sGenG2 b) < lengthG2 y then (vPow 1 - vPow (-1)) * klBasisG2 .w0 y
       else 0) = vPow 1 * klBasisG2 .w0 y
  rw [hkw (y * sGenG2 b), hkw y]
  have hl : lengthG2 (y * sGenG2 b) = lengthG2 y + 1 ∨
      lengthG2 y = lengthG2 (y * sGenG2 b) + 1 := by
    cases b <;> (cases y with
      | one => exact Or.inl rfl
      | w0 => exact Or.inr rfl
      | mid c k => cases c <;> fin_cases k <;> first | exact Or.inl rfl | exact Or.inr rfl)
  rcases hl with hu | hd
  · rw [if_neg (by omega), add_zero, vPow_mul]; congr 1; omega
  · rw [if_pos (by omega), sub_mul, vPow_mul, vPow_mul]
    have he1 : (lengthG2 (y * sGenG2 b) : ℤ) - 6 = -1 + ((lengthG2 y : ℤ) - 6) := by omega
    rw [he1]; abel

private lemma verlindeG2_shift (a c : Fin 5) (ha : a.1 < 3) (Q : LaurentZ) :
    let f (k r : Fin 5) : LaurentZ := if verlindeG2 k c r = true then Q else 0
    let k1 : Fin 5 := ⟨a.1 + 1, by omega⟩
    let k2 : Fin 5 := ⟨a.1 + 2, by omega⟩
    f k2 0 = f k1 1 - f a 0 ∧
    f k2 1 = f k1 0 + f k1 2 - f a 1 ∧
    f k2 2 = f k1 1 + f k1 3 - f a 2 ∧
    f k2 3 = f k1 2 + f k1 4 - f a 3 ∧
    f k2 4 = f k1 3 - f a 4 := by
  have hi : ∀ b : Bool, (if b = true then Q else 0) = (if b = true then (1 : ℤ) else 0) • Q :=
    fun b => by cases b <;> simp
  dsimp only; simp only [hi, ← add_smul, ← sub_smul]
  refine ⟨congrArg (· • Q) ?_, congrArg (· • Q) ?_, congrArg (· • Q) ?_, congrArg (· • Q) ?_,
    congrArg (· • Q) ?_⟩ <;>
    (revert ha; fin_cases a <;> fin_cases c <;> decide)

/-- **Kazhdan-Lusztig Multiplication Law, Lusztig's `a`-Function, Nonnegative Structure Constants
`γ_{x, y, z⁻¹}`, and Distinguished Involutions `𝓓 = {1, s₁, s₂, w₀}` for `W(G_2)`.** -/
theorem heckeG2_kl_aFn_and_gamma :
    (∀ x y : WeylG2, ∃! h : WeylG2 → LaurentZ,
      klBasisG2 x * klBasisG2 y = ∑ z : WeylG2, h z • klBasisG2 z) ∧
    (∀ (x y : WeylG2) (h : WeylG2 → LaurentZ),
      klBasisG2 x * klBasisG2 y = ∑ z : WeylG2, h z • klBasisG2 z →
        ∀ z : WeylG2, (∀ n : ℤ, h z n ≠ 0 → n ≤ (aFnG2 z : ℤ)) ∧
          h z (aFnG2 z : ℤ) = (gammaG2 x y z : ℤ)) ∧
    (∀ z : WeylG2, ∃ x y : WeylG2, gammaG2 x y z ≠ 0) ∧
    (∀ d : WeylG2, klBasisG2 d .one (-(aFnG2 d : ℤ)) ≠ 0 ↔
      d = .one ∨ d = sGenG2 false ∨ d = sGenG2 true ∨ d = .w0) := by
  have hlin : ∀ h : WeylG2 → LaurentZ, (∑ z, h z • klBasisG2 z) = 0 → h = 0 := fun h h0 => by
    have hst : ∀ m : ℕ, ∀ z : WeylG2, 6 - lengthG2 z ≤ m → h z = 0 := by
      intro m; induction m with
      | zero =>
        intro z hz; have : z = .w0 := by cases z <;> (simp [lengthG2] at hz ⊢; try omega)
        subst this; have hv := congrFun h0 .w0
        rw [hecke_sum_apply, hecke_zero_apply] at hv; simp only [hecke_smul_apply] at hv
        rw [Finset.sum_eq_single .w0] at hv
        · have hk1 : klBasisG2 .w0 .w0 = 1 := by
            change (if _ then vPow _ else 0) = vPow 0; rw [if_pos (Or.inl rfl), sub_self]
          rw [hk1, mul_one] at hv; exact hv
        · intro u _ hu; have : klBasisG2 u .w0 = 0 := by
            cases u <;> (simp_all [klBasisG2, lengthG2]; try omega)
          rw [this, mul_zero]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      | succ m ih =>
        intro z hz; have hv := congrFun h0 z
        rw [hecke_sum_apply, hecke_zero_apply] at hv; simp only [hecke_smul_apply] at hv
        rw [Finset.sum_eq_single z] at hv
        · have hk1 : klBasisG2 z z = 1 := by
            change (if _ then vPow _ else 0) = vPow 0; rw [if_pos (Or.inl rfl), sub_self]
          rw [hk1, mul_one] at hv; exact hv
        · intro u _ hu
          by_cases hl : lengthG2 z < lengthG2 u
          · have hu6 : lengthG2 u ≤ 6 := by
              cases u with
              | one => exact Nat.zero_le 6
              | w0 => exact le_rfl
              | mid _ k => have hk := k.2; change k.1 + 1 ≤ 6; omega
            have hle6 : 6 - lengthG2 u ≤ m := Nat.lt_succ_iff.mp (lt_of_lt_of_le
              (Nat.sub_lt_sub_left (lt_of_lt_of_le hl hu6) hl) hz)
            rw [ih u hle6, zero_mul]
          · simp [klBasisG2, hu.symm, hl]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
    exact funext fun z => hst _ z le_rfl
  have hcs : ∀ b, klBasisG2 (sGenG2 b) = stdHeckeG2 (sGenG2 b) + vPow (-1) • (1 : HeckeG2) :=
    fun b => funext fun y => by
      have h1e : (1 : HeckeG2) = stdHeckeG2 .one := rfl
      rw [h1e, hecke_add_apply, hecke_smul_apply]
      cases b <;> (cases y with
        | one => simp [klBasisG2, sGenG2, stdHeckeG2, lengthG2]
        | w0 => simp [klBasisG2, sGenG2, stdHeckeG2, lengthG2]
        | mid c k => cases c <;> fin_cases k <;>
            simp [klBasisG2, sGenG2, stdHeckeG2, lengthG2, show (1 : LaurentZ) = vPow 0 from rfl])
  have hsmul_r : ∀ (r : LaurentZ) (f g : HeckeG2), f * (r • g) = r • (f * g) :=
    fun r f g => map_smul (heckeEndOf f) r g
  have hs_w0 : ∀ b, stdHeckeG2 (sGenG2 b) * klBasisG2 .w0 = vPow 1 • klBasisG2 .w0 := fun b => by
    have h := klBasisG2_sGen_mul b .w0
    rw [hcs b, add_mul, hecke_smul_mul, one_mul, add_smul] at h; exact add_right_cancel h
  have hw0_s : ∀ b, klBasisG2 .w0 * klBasisG2 (sGenG2 b) =
      (vPow 1 + vPow (-1)) • klBasisG2 .w0 := fun b => by
    rw [hcs b, mul_add, klBasisG2_w0_mul_std b, hsmul_r, mul_one, add_smul]
  let degLe (d : ℤ) (p : LaurentZ) : Prop := ∀ n : ℤ, p n ≠ 0 → n ≤ d
  have hdz : ∀ d, degLe d 0 := fun _ _ h => False.elim (h rfl)
  have hda : ∀ {d : ℤ} {p q : LaurentZ}, degLe d p → degLe d q → degLe d (p + q) :=
    fun {_ p _} hp hq n hn =>
      if h1 : p n = 0 then hq n (fun h2 => hn (by rw [Finsupp.add_apply, h1, h2, add_zero]))
      else hp n h1
  have hds : ∀ {d : ℤ} {p q : LaurentZ}, degLe d p → degLe d q → degLe d (p - q) :=
    fun {_ p _} hp hq n hn =>
      if h1 : p n = 0 then hq n (fun h2 => hn (by rw [Finsupp.sub_apply, h1, h2, sub_zero]))
      else hp n h1
  have hdi : ∀ m : ℤ, degLe 0 (Finsupp.single (0 : ℤ) m) := fun _ n hn => by
    by_contra h; exact hn (Finsupp.single_eq_of_ne (by omega))
  have hdv : ∀ {d : ℤ} {p : LaurentZ}, degLe d p → degLe (d + 1) ((vPow 1 + vPow (-1)) * p) :=
    fun {_ p} hp n hn => by
    have hmv : ∀ (m : ℤ) (p : LaurentZ) (n : ℤ), (vPow m * p) n = p (n - m) := fun m p n =>
      Finsupp.induction_linear p (by simp)
        (fun _ _ ha hb => by simp [mul_add, ha, hb]) fun a c => by
        change (laurentMul (Finsupp.single m 1) (Finsupp.single a c)) n = _
        rw [laurentMul_single, one_mul]
        by_cases h : n = m + a
        · subst h; simp
        · rw [Finsupp.single_apply, if_neg (Ne.symm h), Finsupp.single_apply, if_neg (by omega)]
    rw [add_mul, Finsupp.add_apply, hmv, hmv] at hn
    by_cases h1 : p (n - 1) = 0
    · have := hp (n - -1) (fun h2 => hn (by rw [h1, h2, add_zero])); omega
    · have := hp (n - 1) h1; omega
  have hdq : degLe 1 (vPow 1 + vPow (-1)) := by
    have h : (vPow 1 + vPow (-1)) * Finsupp.single (0 : ℤ) 1 = vPow 1 + vPow (-1) := mul_one _
    have hd := hdv (hdi 1); rw [h] at hd; exact hd
  let midInv (k : Fin 5) : Prop :=
    ∀ (b j : Bool) (q : Fin 5), ∃ pw : LaurentZ, degLe ((k.1 : ℤ) + 1) pw ∧
      if j = endGenG2 b k then
        klBasisG2 (.mid b k) * klBasisG2 (.mid j q) =
          (∑ r : Fin 5, (if verlindeG2 k q r = true then vPow 1 + vPow (-1) else 0) •
            klBasisG2 (.mid b r)) + pw • klBasisG2 .w0
      else ∃ m : Fin 5 → ℤ,
        klBasisG2 (.mid b k) * klBasisG2 (.mid j q) =
          (∑ r : Fin 5, Finsupp.single (0 : ℤ) (m r) • klBasisG2 (.mid b r)) + pw • klBasisG2 .w0
  have hsh : ∀ (b : Bool) (α : Fin 5 → LaurentZ),
      klBasisG2 (sGenG2 b) * (∑ r : Fin 5, α r • klBasisG2 (.mid (!b) r)) =
        α 1 • klBasisG2 (.mid b 0) + (α 0 + α 2) • klBasisG2 (.mid b 1) +
        (α 1 + α 3) • klBasisG2 (.mid b 2) + (α 2 + α 4) • klBasisG2 (.mid b 3) +
        α 3 • klBasisG2 (.mid b 4) + α 4 • klBasisG2 .w0 := fun b α => by
    rw [Fin.sum_univ_five]; simp only [mul_add, hsmul_r, klBasisG2_sGen_mul, Bool.not_eq_self,
      ↓reduceIte, smul_add, add_smul]; abel
  have hm0 : midInv 0 := fun b j q => by
    by_cases hj : j = b
    · subst j; refine ⟨0, hdz _, ?_⟩
      have he0 : b = endGenG2 b 0 := rfl
      rw [if_pos he0, zero_smul, add_zero]
      have hm := klBasisG2_sGen_mul b (.mid b q); simp only [↓reduceIte] at hm
      change klBasisG2 (sGenG2 b) * _ = _; rw [hm]
      symm; rw [Finset.sum_eq_single q]
      · have : verlindeG2 0 q q = true := by fin_cases q <;> rfl
        rw [if_pos this]
      · intro r _ hr
        have : verlindeG2 0 q r = false := by
          fin_cases q <;> fin_cases r <;> first | exact False.elim (hr rfl) | rfl
        simp [this]
      · intro hm; exact False.elim (hm (Finset.mem_univ q))
    · have hjb : j = !b := by cases b <;> cases j <;> simp_all
      subst hjb; have hne : (!b) ≠ endGenG2 b 0 := by simp [endGenG2]
      have h1 : ∀ f : HeckeG2, Finsupp.single (0 : ℤ) (1 : ℤ) • f = f := fun f => by
        change (1 : LaurentZ) • f = f; exact one_smul LaurentZ f
      have hsg : klBasisG2 (.mid b 0) = klBasisG2 (sGenG2 b) := by cases b <;> rfl
      fin_cases q
      · exact ⟨0, hdz _, by rw [if_neg hne, hsg]; exact ⟨fun r => if r = 1 then 1 else 0, by
          rw [Fin.sum_univ_five]; simpa [h1] using klBasisG2_sGen_mul b (.mid (!b) 0)⟩⟩
      · exact ⟨0, hdz _, by rw [if_neg hne, hsg]; exact ⟨fun r => if r = 2 ∨ r = 0 then 1 else 0, by
          rw [Fin.sum_univ_five]; simpa [h1, add_comm] using klBasisG2_sGen_mul b (.mid (!b) 1)⟩⟩
      · exact ⟨0, hdz _, by rw [if_neg hne, hsg]; exact ⟨fun r => if r = 3 ∨ r = 1 then 1 else 0, by
          rw [Fin.sum_univ_five]; simpa [h1, add_comm] using klBasisG2_sGen_mul b (.mid (!b) 2)⟩⟩
      · exact ⟨0, hdz _, by rw [if_neg hne, hsg]; exact ⟨fun r => if r = 4 ∨ r = 2 then 1 else 0, by
          rw [Fin.sum_univ_five]; simpa [h1, add_comm] using klBasisG2_sGen_mul b (.mid (!b) 3)⟩⟩
      · exact ⟨Finsupp.single (0 : ℤ) 1, fun n hn => by have := hdi 1 n hn; omega, by
          rw [if_neg hne, hsg]; exact ⟨fun r => if r = 3 then 1 else 0, by
            rw [Fin.sum_univ_five]
            simpa [h1, add_comm] using klBasisG2_sGen_mul b (.mid (!b) 4)⟩⟩
  have hm1 : midInv 1 := fun b j q => by
    rcases hm0 (!b) j q with ⟨pw, hpw, h0⟩
    have hrec : klBasisG2 (.mid b 1) = klBasisG2 (sGenG2 b) * klBasisG2 (.mid (!b) 0) := by
      simp [klBasisG2_sGen_mul]
    have hend : endGenG2 (!b) 0 = endGenG2 b 1 := rfl
    by_cases hj : j = endGenG2 b 1
    · rw [if_pos (hj.trans hend.symm)] at h0
      refine ⟨(if verlindeG2 0 q 4 = true then vPow 1 + vPow (-1) else 0) +
        (vPow 1 + vPow (-1)) * pw,
        hda (by split_ifs; exacts [fun n hn => by have := hdq n hn; omega, hdz _])
          (fun n hn => by have := hdv hpw n hn; omega), ?_⟩
      let Q := vPow 1 + vPow (-1)
      have hqv : ∀ (k r : Fin 5),
          (if verlindeG2 k q r = true then vPow 1 + vPow (-1) else 0) =
            (if verlindeG2 k q r = true then (1 : ℤ) else 0) • Q := fun k r => by
        cases verlindeG2 k q r <;> simp [Q]
      rw [if_pos hj, hrec, mul_assoc, h0, mul_add,
        hsh b (fun r => if verlindeG2 0 q r = true then vPow 1 + vPow (-1) else 0),
        hsmul_r, klBasisG2_sGen_mul, smul_smul, mul_comm pw, Fin.sum_univ_five, add_smul]
      simp only [hqv]
      fin_cases q <;>
        (dsimp [verlindeG2]
         simp only [one_smul, zero_smul, add_zero, zero_add, add_smul]; try abel)
    · rw [if_neg (fun h => hj (h.trans hend))] at h0; rcases h0 with ⟨m, h0⟩
      refine ⟨Finsupp.single (0 : ℤ) (m 4) + (vPow 1 + vPow (-1)) * pw,
        hda (fun n hn => by have := hdi (m 4) n hn; omega)
          (fun n hn => by have := hdv hpw n hn; omega), ?_⟩
      rw [if_neg hj, hrec, mul_assoc, h0, mul_add, hsh b (fun r => Finsupp.single (0 : ℤ) (m r)),
        hsmul_r, klBasisG2_sGen_mul, smul_smul, mul_comm pw]
      refine ⟨![m 1, m 0 + m 2, m 1 + m 3, m 2 + m 4, m 3], ?_⟩
      rw [Fin.sum_univ_five]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.isValue, Finsupp.single_add, add_smul]; abel
  have hst : ∀ (k₀ k₁ k₂ : Fin 5), k₁.1 = k₀.1 + 1 → k₂.1 = k₁.1 + 1 →
      (∀ b, klBasisG2 (.mid b k₂) =
        klBasisG2 (sGenG2 b) * klBasisG2 (.mid (!b) k₁) - klBasisG2 (.mid b k₀)) →
      midInv k₀ → midInv k₁ → midInv k₂ := fun k₀ k₁ k₂ hk1 hk2 hrec i0 i1 b j q => by
    rcases i0 b j q with ⟨pw₀, d₀, h0⟩; rcases i1 (!b) j q with ⟨pw₁, d₁, h1⟩
    have he1 : endGenG2 (!b) k₁ = endGenG2 b k₂ := by
      have hm : k₂.1 % 2 = (k₁.1 + 1) % 2 := congrArg (· % 2) hk2
      unfold endGenG2; rw [hm]; rcases Nat.mod_two_eq_zero_or_one k₁.1 with h | h <;>
        (have h' : (k₁.1 + 1) % 2 = 1 - k₁.1 % 2 := by omega
         rw [h', h]; cases b <;> rfl)
    have he0 : endGenG2 b k₀ = endGenG2 b k₂ := by
      have hm : k₂.1 % 2 = k₀.1 % 2 := by omega
      unfold endGenG2; rw [hm]
    by_cases hj : j = endGenG2 b k₂
    · rw [if_pos (hj.trans he1.symm)] at h1; rw [if_pos (hj.trans he0.symm)] at h0
      refine ⟨(if verlindeG2 k₁ q 4 = true then vPow 1 + vPow (-1) else 0) +
        (vPow 1 + vPow (-1)) * pw₁ - pw₀,
        hds (hda (by split_ifs; exacts [fun n hn => by have := hdq n hn; omega, hdz _])
          (fun n hn => by have := hdv d₁ n hn; omega))
          (fun n hn => by have := d₀ n hn; omega), ?_⟩
      have ha3 : k₀.1 < 3 := by have := k₂.2; omega
      have ha1 : k₀.1 + 1 < 5 := by omega
      have ha2 : k₀.1 + 2 < 5 := by omega
      have hk1e : k₁ = ⟨k₀.1 + 1, ha1⟩ := Fin.ext hk1
      have hk2e : k₂ = ⟨k₀.1 + 2, ha2⟩ := Fin.ext (hk2.trans (congrArg (· + 1) hk1))
      subst hk1e; subst hk2e
      rcases verlindeG2_shift k₀ q ha3 (vPow 1 + vPow (-1)) with ⟨e0, e1, e2, e3, e4⟩
      dsimp only at e0 e1 e2 e3 e4
      rw [if_pos hj, hrec b, sub_mul, mul_assoc, h1, h0, mul_add,
        hsh b (fun r => if verlindeG2 ⟨k₀.1 + 1, _⟩ q r = true then vPow 1 + vPow (-1) else 0),
        hsmul_r, klBasisG2_sGen_mul, smul_smul, mul_comm pw₁]
      conv_rhs => arg 1; rw [Fin.sum_univ_five]
      conv_lhs => arg 2; arg 1; rw [Fin.sum_univ_five]
      rw [e0, e1, e2, e3, e4]; simp only [sub_smul, add_smul]; abel
    · rw [if_neg (fun h => hj (h.trans he1))] at h1; rw [if_neg (fun h => hj (h.trans he0))] at h0
      rcases h1 with ⟨m₁, h1⟩; rcases h0 with ⟨m₀, h0⟩
      refine ⟨Finsupp.single (0 : ℤ) (m₁ 4) + (vPow 1 + vPow (-1)) * pw₁ - pw₀,
        hds (hda (fun n hn => by have := hdi (m₁ 4) n hn; omega)
          (fun n hn => by have := hdv d₁ n hn; omega))
          (fun n hn => by have := d₀ n hn; omega), ?_⟩
      rw [if_neg hj, hrec b, sub_mul, mul_assoc, h1, h0, mul_add,
        hsh b (fun r => Finsupp.single (0 : ℤ) (m₁ r)), hsmul_r,
        klBasisG2_sGen_mul, smul_smul, mul_comm pw₁]
      refine ⟨![m₁ 1 - m₀ 0, m₁ 0 + m₁ 2 - m₀ 1, m₁ 1 + m₁ 3 - m₀ 2,
        m₁ 2 + m₁ 4 - m₀ 3, m₁ 3 - m₀ 4], ?_⟩
      rw [Fin.sum_univ_five, Fin.sum_univ_five]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
        Finsupp.single_sub, Finsupp.single_add, sub_smul, add_smul]; abel
  have hm2 := hst 0 1 2 rfl rfl
    (fun b => eq_sub_of_add_eq (by rw [klBasisG2_sGen_mul]; simp)) hm0 hm1
  have hm3 := hst 1 2 3 rfl rfl
    (fun b => eq_sub_of_add_eq (by rw [klBasisG2_sGen_mul]; simp)) hm1 hm2
  have hm4 := hst 2 3 4 rfl rfl
    (fun b => eq_sub_of_add_eq (by rw [klBasisG2_sGen_mul]; simp)) hm2 hm3
  have hmid : ∀ k, midInv k := fun k => by fin_cases k; exacts [hm0, hm1, hm2, hm3, hm4]
  have hw0_r : ∀ x : WeylG2, ∃ p : LaurentZ, klBasisG2 x * klBasisG2 .w0 = p • klBasisG2 .w0 ∧
      degLe (lengthG2 x : ℤ) p ∧ p 6 = if x = .w0 then 1 else 0 := by
    have hstd : ∀ u : WeylG2, stdHeckeG2 u * klBasisG2 .w0 =
        vPow (lengthG2 u : ℤ) • klBasisG2 .w0 := by
      have ha : ∀ (n : ℕ) (b : Bool), heckeAltLeft b n (klBasisG2 .w0) =
          vPow (n : ℤ) • klBasisG2 .w0 := by
        intro n; induction n with
        | zero => intro _; exact (one_smul LaurentZ _).symm
        | succ n ih => intro b; simp only [heckeAltLeft, LinearMap.coe_comp, Function.comp_apply,
            ih (!b), map_smul, ← heckeGenLeft_eq_mul, hs_w0, smul_smul, vPow_mul, Nat.cast_add,
            Nat.cast_one]
      intro u
      have he : stdHeckeG2 u * klBasisG2 .w0 = heckeWordLeft u (klBasisG2 .w0) :=
        LinearMap.congr_fun (hecke_end_eq_of_apply_one (heckeEndOf_comm_right _)
          (heckeWordLeft_comm_right u)
          ((heckeEndOf_apply_one _).trans (heckeWordLeft_one u).symm)) _
      rw [he]; cases u with
      | one => exact (one_smul LaurentZ _).symm
      | mid b k => simpa [heckeWordLeft, lengthG2] using ha (k.1 + 1) b
      | w0 => exact ha 6 false
    intro x; refine ⟨∑ u, klBasisG2 x u * vPow (lengthG2 u : ℤ), ?_, ?_, ?_⟩
    · have hx : klBasisG2 x = ∑ u, klBasisG2 x u • stdHeckeG2 u := (hecke_sum_std _).symm
      conv_lhs => rw [hx]
      simp only [Finset.sum_mul, hecke_smul_mul, hstd, smul_smul, Finset.sum_smul]
    · intro n hn; rw [Finsupp.finsetSum_apply] at hn
      rcases Finset.exists_ne_zero_of_sum_ne_zero hn with ⟨u, _, hu⟩
      simp only [klBasisG2] at hu; split_ifs at hu with h
      · rw [vPow_mul] at hu; have : lengthG2 u ≤ lengthG2 x := by rcases h with rfl | h <;> omega
        have : n = (lengthG2 u : ℤ) - (lengthG2 x : ℤ) + (lengthG2 u : ℤ) := by
          by_contra hne; exact hu (Finsupp.single_eq_of_ne hne)
        omega
      · simp at hu
    · rw [Finsupp.finsetSum_apply]
      by_cases hxw : x = .w0
      · subst hxw; rw [if_pos rfl, Finset.sum_eq_single .w0]
        · change (klBasisG2 .w0 .w0 * vPow 6) 6 = 1
          have hkw : klBasisG2 .w0 .w0 = vPow 0 := by
            change (if _ then _ else _) = _; rw [if_pos (Or.inl rfl)]; rfl
          rw [hkw, vPow_mul, zero_add]; exact Finsupp.single_eq_same
        · intro u _ hu
          have hl : lengthG2 u < 6 := by
            cases u with
            | one => decide | w0 => exact False.elim (hu rfl)
            | mid _ k => have := k.2; change k.1 + 1 < 6; omega
          have hku : klBasisG2 .w0 u = vPow ((lengthG2 u : ℤ) - 6) := by
            have hl' : lengthG2 u < lengthG2 .w0 := hl
            change (if _ then _ else _) = _; rw [if_pos (Or.inr hl')]; rfl
          rw [hku, vPow_mul]; exact Finsupp.single_eq_of_ne (by omega)
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      · rw [if_neg hxw]; refine Finset.sum_eq_zero fun u _ => ?_
        have : lengthG2 x < 6 := by
          cases x with
          | one => decide | w0 => exact False.elim (hxw rfl)
          | mid _ k => have := k.2; change k.1 + 1 < 6; omega
        simp only [klBasisG2]; split_ifs with h
        · rw [vPow_mul]; have : lengthG2 u ≤ lengthG2 x := by rcases h with rfl | h <;> omega
          exact Finsupp.single_eq_of_ne (by omega)
        · rfl
  have hc1 : klBasisG2 .one = 1 := funext fun u => by
    cases u with
    | one => rfl | w0 => rfl
    | mid c k => cases c <;> fin_cases k <;> rfl
  have hw0_l : ∀ y : WeylG2, y ≠ .w0 → ∃ p, klBasisG2 .w0 * klBasisG2 y = p • klBasisG2 .w0 ∧
      degLe 5 p := by
    let wInv (k : Fin 5) := ∀ b, ∃ p, klBasisG2 .w0 * klBasisG2 (.mid b k) = p • klBasisG2 .w0 ∧
      degLe ((k.1 : ℤ) + 1) p
    have w0 : wInv 0 := fun b => ⟨vPow 1 + vPow (-1), by cases b <;> exact hw0_s _, hdq⟩
    have w1 : wInv 1 := fun b => ⟨(vPow 1 + vPow (-1)) * (vPow 1 + vPow (-1)), by
      have : klBasisG2 (.mid b 1) = klBasisG2 (sGenG2 b) * klBasisG2 (sGenG2 (!b)) := by
        cases b <;>
          (rw [show sGenG2 (!_) = .mid _ 0 from rfl, klBasisG2_sGen_mul]; simp)
      rw [this, ← mul_assoc, hw0_s, hecke_smul_mul, hw0_s, smul_smul], hdv hdq⟩
    have ws : ∀ (k₀ k₁ k₂ : Fin 5), k₁.1 = k₀.1 + 1 → k₂.1 = k₁.1 + 1 →
        (∀ b, klBasisG2 (.mid b k₂) =
          klBasisG2 (sGenG2 b) * klBasisG2 (.mid (!b) k₁) - klBasisG2 (.mid b k₀)) →
        wInv k₀ → wInv k₁ → wInv k₂ := fun k₀ k₁ k₂ _ _ hr i0 i1 b => by
      rcases i0 b with ⟨p₀, e₀, d₀⟩; rcases i1 (!b) with ⟨p₁, e₁, d₁⟩
      exact ⟨(vPow 1 + vPow (-1)) * p₁ - p₀,
        by rw [hr b, mul_sub, ← mul_assoc, hw0_s, hecke_smul_mul, e₁, e₀, smul_smul, sub_smul],
        hds (fun n hn => by have := hdv d₁ n hn; omega)
          (fun n hn => by have := d₀ n hn; omega)⟩
    have w2 := ws 0 1 2 rfl rfl
      (fun b => eq_sub_of_add_eq (by rw [klBasisG2_sGen_mul]; simp)) w0 w1
    have w3 := ws 1 2 3 rfl rfl
      (fun b => eq_sub_of_add_eq (by rw [klBasisG2_sGen_mul]; simp)) w1 w2
    have w4 := ws 2 3 4 rfl rfl
      (fun b => eq_sub_of_add_eq (by rw [klBasisG2_sGen_mul]; simp)) w2 w3
    intro y hy; cases y with
    | one => exact ⟨Finsupp.single (0 : ℤ) 1,
        by rw [hc1, mul_one]; exact (one_smul LaurentZ _).symm,
        fun n hn => by have := hdi 1 n hn; omega⟩
    | w0 => exact False.elim (hy rfl)
    | mid b k =>
      obtain ⟨p, ep, dp⟩ : ∃ p, klBasisG2 .w0 * klBasisG2 (.mid b k) = p • klBasisG2 .w0 ∧
          degLe ((k.1 : ℤ) + 1) p := by fin_cases k; exacts [w0 b, w1 b, w2 b, w3 b, w4 b]
      exact ⟨p, ep, fun n hn => by have := dp n hn; omega⟩
  have hok : ∀ x y : WeylG2, ∃ h : WeylG2 → LaurentZ,
      klBasisG2 x * klBasisG2 y = ∑ z, h z • klBasisG2 z ∧
      ∀ z, degLe (aFnG2 z : ℤ) (h z) ∧ h z (aFnG2 z : ℤ) = (gammaG2 x y z : ℤ) := fun x y => by
    have h1l : Finsupp.single (0 : ℤ) (1 : ℤ) = (1 : LaurentZ) := rfl
    cases x with
    | one =>
      refine ⟨fun z => if z = y then Finsupp.single (0 : ℤ) 1 else 0,
        by rw [hc1, one_mul]; simp [h1l], fun z => ?_⟩
      by_cases hz : z = y
      · subst hz; dsimp only; rw [if_pos rfl]
        exact ⟨fun n hn => by have := hdi 1 n hn; omega, by cases z <;> simp [aFnG2, gammaG2]⟩
      · dsimp only; rw [if_neg hz]; refine ⟨hdz _, ?_⟩
        have hg : gammaG2 .one y z = 0 := by
          cases y <;> cases z
          exacts [False.elim (hz rfl), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl]
        simp [hg]
    | w0 =>
      by_cases hy : y = .w0
      · subst hy; rcases hw0_r .w0 with ⟨p, ep, dp, hp6⟩
        refine ⟨fun z => if z = .w0 then p else 0, by simpa using ep, fun z => ?_⟩
        dsimp only; by_cases hz : z = .w0
        · subst hz; rw [if_pos rfl]; exact ⟨dp, hp6⟩
        · rw [if_neg hz]
          have hg : gammaG2 .w0 .w0 z = 0 := by
            cases z <;> first | exact False.elim (hz rfl) | rfl
          exact ⟨hdz _, by simp [hg]⟩
      · rcases hw0_l y hy with ⟨p, ep, dp⟩
        have hp6 : p 6 = 0 := by by_contra h; have := dp 6 h; omega
        refine ⟨fun z => if z = .w0 then p else 0, by simpa using ep, fun z => ?_⟩
        dsimp only; by_cases hz : z = .w0
        · subst hz; rw [if_pos rfl]
          have hg : gammaG2 .w0 y .w0 = 0 := by
            cases y <;> first | exact False.elim (hy rfl) | rfl
          exact ⟨fun n hn => by have := dp n hn; change n ≤ 6; omega, by simp [aFnG2, hg, hp6]⟩
        · rw [if_neg hz]
          have hg : gammaG2 .w0 y z = 0 := by
            cases y <;> cases z <;> first | exact False.elim (hz rfl) | rfl
          exact ⟨hdz _, by simp [hg]⟩
    | mid b k =>
      have hk5 : k.1 < 5 := k.2
      cases y with
      | one =>
        refine ⟨fun z => if z = .mid b k then Finsupp.single (0 : ℤ) 1 else 0,
          by rw [hc1, mul_one]; simp [h1l], fun z => ?_⟩
        dsimp only; by_cases hz : z = .mid b k
        · subst hz; rw [if_pos rfl]
          exact ⟨fun n hn => by have := hdi 1 n hn; change n ≤ 1; omega,
            Finsupp.single_eq_of_ne (by decide : (1 : ℤ) ≠ 0)⟩
        · rw [if_neg hz]; exact ⟨hdz _, by cases z <;> rfl⟩
      | w0 =>
        rcases hw0_r (.mid b k) with ⟨p, ep, dp, hp6⟩
        refine ⟨fun z => if z = .w0 then p else 0, by simpa using ep, fun z => ?_⟩
        dsimp only; by_cases hz : z = .w0
        · subst hz; rw [if_pos rfl]
          exact ⟨fun n hn => by
            have := dp n hn; change n ≤ (k.1 : ℤ) + 1 at this; change n ≤ 6; omega, hp6⟩
        · rw [if_neg hz]; exact ⟨hdz _, by cases z <;> rfl⟩
      | mid j q =>
        rcases hmid k b j q with ⟨pw, dpw, hm⟩
        have hpw6 : pw 6 = 0 := by by_contra h; have := dpw 6 h; omega
        have hsm : ∀ α : Fin 5 → LaurentZ,
            (∑ z : WeylG2, (match z with
              | .one => 0 | .w0 => pw | .mid c r => if c = b then α r else 0) • klBasisG2 z) =
            (∑ r : Fin 5, α r • klBasisG2 (.mid b r)) + pw • klBasisG2 .w0 := fun α => by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ WeylG2.w0), add_comm]
          congr 1
          let s : Finset WeylG2 :=
            Finset.univ.map ⟨WeylG2.mid b, fun _ _ h => (WeylG2.mid.inj h).2⟩
          rw [← Finset.sum_subset (s₁ := s)
            (fun x hx => by
              rcases Finset.mem_map.mp hx with ⟨r, _, rfl⟩; simp)
            (fun x hxm hxs => by
              cases x with
              | one => exact zero_smul _ _
              | w0 => simp at hxm
              | mid c r =>
                have hc : c ≠ b := fun h =>
                  hxs (by subst h; exact Finset.mem_map.mpr ⟨r, Finset.mem_univ r, rfl⟩)
                simp [hc]), Finset.sum_map]
          exact Finset.sum_congr rfl fun r _ =>
            congrArg (· • klBasisG2 (.mid b r)) (if_pos rfl)
        have hq1 : (vPow 1 + vPow (-1)) 1 = 1 := by simp [vPow]
        by_cases hj : j = endGenG2 b k
        · rw [if_pos hj] at hm
          refine ⟨fun z => match z with
              | .one => 0
              | .w0 => pw
              | .mid c r =>
                if c = b then (if verlindeG2 k q r = true then vPow 1 + vPow (-1) else 0) else 0,
            hm.trans (hsm _).symm, fun z => ?_⟩
          cases z with
          | one => simp [gammaG2, hdz]
          | w0 => exact ⟨fun n hn => by have := dpw n hn; change n ≤ 6; omega,
              by simpa [aFnG2, gammaG2] using hpw6⟩
          | mid c r =>
            by_cases hc : c = b <;> by_cases hv : verlindeG2 k q r = true <;>
              simp [aFnG2, gammaG2, hj, hc, hv, hq1, hdq, hdz]
        · rw [if_neg hj] at hm; rcases hm with ⟨m, hm⟩
          refine ⟨fun z => match z with
            | .one => 0 | .w0 => pw | .mid c r => if c = b then Finsupp.single (0 : ℤ) (m r) else 0,
            hm.trans (hsm _).symm, fun z => ?_⟩
          cases z with
          | one => simp [gammaG2, hdz]
          | w0 => exact ⟨fun n hn => by have := dpw n hn; change n ≤ 6; omega,
              by simpa [aFnG2, gammaG2] using hpw6⟩
          | mid c r =>
            by_cases hc : c = b
            · subst hc; dsimp only [aFnG2, gammaG2]
              rw [if_pos rfl, if_neg (fun h => hj h.2.1), Nat.cast_zero]
              exact ⟨fun n hn => by have := hdi (m r) n hn; omega,
                Finsupp.single_eq_of_ne (by decide : (1 : ℤ) ≠ 0)⟩
            · simp [aFnG2, gammaG2, hj, hc, hdz]
  refine ⟨fun x y => ?_, fun x y h hh z => ?_, fun z => ?_, fun d => ?_⟩
  · rcases hok x y with ⟨h, hh, _⟩
    exact ⟨h, hh, fun h' hh' => sub_eq_zero.mp (hlin (h' - h) (by
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]; rw [← hh', ← hh, sub_self]))⟩
  · rcases hok x y with ⟨h₀, hh₀, hp₀⟩
    have he : h = h₀ := sub_eq_zero.mp (hlin (h - h₀) (by
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]; rw [← hh, ← hh₀, sub_self]))
    subst he; exact hp₀ z
  · cases z with
    | one => exact ⟨.one, .one, by simp [gammaG2]⟩
    | w0 => exact ⟨.w0, .w0, by simp [gammaG2]⟩
    | mid b k => exact ⟨.mid b 0, .mid b k, by fin_cases k <;> simp [gammaG2, endGenG2, verlindeG2]⟩
  · have hko : ∀ d : WeylG2, klBasisG2 d .one = vPow (-(lengthG2 d : ℤ)) := fun d => by
      cases d <;> simp [klBasisG2, lengthG2]
    rw [hko]; unfold vPow
    cases d with
    | one => simp [lengthG2, aFnG2]
    | w0 => simp [lengthG2, aFnG2]
    | mid b k => cases b <;> fin_cases k <;> simp [lengthG2, aFnG2, sGenG2]

/-- Lusztig's asymptotic Iwahori-Hecke algebra `J(W(G_2))` over `ℂ`, with canonical basis
`tBasisG2 w = t_w` (`w ∈ W(G_2)`), product `t_x * t_y = ∑_z γ_{x, y, z⁻¹} t_z`, and identity
`1_J = t_1 + t_{s_1} + t_{s_2} + t_{w_0}`. -/
def AsymptoticHeckeG2 : Type := WeylG2 → ℂ

noncomputable instance instAddCommGroupAsympG2 : AddCommGroup AsymptoticHeckeG2 :=
  inferInstanceAs (AddCommGroup (WeylG2 → ℂ))
noncomputable instance instModuleComplexAsympG2 : Module ℂ AsymptoticHeckeG2 :=
  inferInstanceAs (Module ℂ (WeylG2 → ℂ))
instance instFiniteAsympG2 : Module.Finite ℂ AsymptoticHeckeG2 :=
  inferInstanceAs (Module.Finite ℂ (WeylG2 → ℂ))

/-- Canonical basis element `t_w ∈ J(W(G_2))` (`w : WeylG2`). -/
def tBasisG2 (w : WeylG2) : AsymptoticHeckeG2 := fun z => if z = w then 1 else 0
/-- Canonical basis `{t_w | w ∈ W(G_2)}` of `J(W(G_2))` (arXiv:2510.21499v2, Section 7.2). -/
def asymptoticBasisSetG2 : Set AsymptoticHeckeG2 := Set.range tBasisG2
/-- Multiplication on `J(W(G_2))` given by Lusztig's leading coefficients `gammaG2`. -/
noncomputable def asympMulG2 (a b : AsymptoticHeckeG2) : AsymptoticHeckeG2 :=
  fun z => ∑ x : WeylG2, ∑ y : WeylG2, a x * b y * (gammaG2 x y z : ℂ)
/-- Multiplicative identity `t_1 + t_{s_1} + t_{s_2} + t_{w_0}` of `J(W(G_2))`. -/
def asympOneG2 : AsymptoticHeckeG2
  | .one => 1 | .mid _ 0 => 1 | .w0 => 1 | _ => 0

/-- Slice-`1` fiber-trace matrix of `g2IrredBundle b k` on `X_{G_2} × X_{G_2}`. -/
def midSlice1 : Bool → Fin 5 → Matrix (Option (Fin 3)) (Option (Fin 3)) ℂ
  | false, 0 => fun x y => if x = none ∧ y = none then 1 else 0
  | false, 1 => fun x y => if x = none ∧ y ≠ none then 1 else 0
  | false, 2 => fun x y => if x = none ∧ y = none then 2 else 0
  | false, 3 => fun x y => if x = none ∧ y ≠ none then 1 else 0
  | false, 4 => fun x y => if x = none ∧ y = none then 1 else 0
  | true, 0 => fun x y => if x ≠ none ∧ x = y then 1 else 0
  | true, 1 => fun x y => if x ≠ none ∧ y = none then 1 else 0
  | true, 2 => fun x y => if x ≠ none ∧ y ≠ none ∧ x ≠ y then 1 else 0
  | true, 3 => fun x y => if x ≠ none ∧ y = none then 1 else 0
  | true, 4 => fun x y => if x ≠ none ∧ x = y then 1 else 0

/-- Slice-`(0 1)` fiber-trace matrix of `g2IrredBundle b k` on `{none, some 2}`. -/
def midSlice2 : Bool → Fin 5 → Matrix (Fin 2) (Fin 2) ℂ
  | false, 0 => fun i j => if i = 0 ∧ j = 0 then 1 else 0
  | false, 1 => fun i j => if i = 0 ∧ j = 1 then 1 else 0
  | false, 2 => 0
  | false, 3 => fun i j => if i = 0 ∧ j = 1 then -1 else 0
  | false, 4 => fun i j => if i = 0 ∧ j = 0 then -1 else 0
  | true, 0 => fun i j => if i = 1 ∧ j = 1 then 1 else 0
  | true, 1 => fun i j => if i = 1 ∧ j = 0 then 1 else 0
  | true, 2 => 0
  | true, 3 => fun i j => if i = 1 ∧ j = 0 then -1 else 0
  | true, 4 => fun i j => if i = 1 ∧ j = 1 then -1 else 0

/-- Slice-`(0 1 2)` fiber-trace scalar of `g2IrredBundle b k` at `(none, none)`. -/
def midSlice3 : Bool → Fin 5 → ℂ
  | false, 0 => 1 | false, 2 => -1 | false, 4 => 1 | _, _ => 0

private lemma midSlice1_eq_canon (b : Bool) (k : Fin 5) :
    midSlice1 b k = match b, k with
      | false, 0 => midSlice1 false 0
      | false, 1 => midSlice1 false 1
      | false, 2 => (2 : ℂ) • midSlice1 false 0
      | false, 3 => midSlice1 false 1
      | false, 4 => midSlice1 false 0
      | true, 0 => midSlice1 true 0
      | true, 1 => midSlice1 true 1
      | true, 2 => midSlice1 true 2
      | true, 3 => midSlice1 true 1
      | true, 4 => midSlice1 true 0 := by
  cases b <;> fin_cases k <;> try rfl
  exact Matrix.ext fun x y => by
    change _ = (2 : ℂ) * midSlice1 false 0 x y; dsimp [midSlice1]; split_ifs <;> norm_num

private lemma midSlice1_canon_mul :
    let m00 := midSlice1 false 0; let m01 := midSlice1 false 1
    let m11 := midSlice1 true 0; let m10 := midSlice1 true 1; let m12 := midSlice1 true 2
    m00 * m00 = m00 ∧ m00 * m01 = m01 ∧
    m01 * m10 = (3 : ℂ) • m00 ∧ m01 * m11 = m01 ∧ m01 * m12 = (2 : ℂ) • m01 ∧
    m10 * m00 = m10 ∧ m10 * m01 = m11 + m12 ∧
    m11 * m10 = m10 ∧ m11 * m11 = m11 ∧ m11 * m12 = m12 ∧
    m12 * m10 = (2 : ℂ) • m10 ∧ m12 * m11 = m12 ∧ m12 * m12 = (2 : ℂ) • m11 + m12 := by
  have hopt : ∀ P : Option (Fin 3) → ℂ,
      (∑ z, P z) = P none + P (some 0) + P (some 1) + P (some 2) := fun P => by
    rw [Fintype.sum_option, Fin.sum_univ_three]; ring
  have mk : ∀ A B C : Matrix (Option (Fin 3)) (Option (Fin 3)) ℂ,
      (∀ x y, A x none * B none y + A x (some 0) * B (some 0) y +
        A x (some 1) * B (some 1) y + A x (some 2) * B (some 2) y = C x y) → A * B = C :=
    fun A B C h => Matrix.ext fun x y => by rw [Matrix.mul_apply, hopt]; exact h x y
  refine ⟨mk _ _ _ ?_, mk _ _ _ ?_, mk _ _ _ ?_, mk _ _ _ ?_, mk _ _ _ ?_, mk _ _ _ ?_,
    mk _ _ _ ?_, mk _ _ _ ?_, mk _ _ _ ?_, mk _ _ _ ?_, mk _ _ _ ?_, mk _ _ _ ?_, mk _ _ _ ?_⟩
  all_goals
    intro x y
    have hma : ∀ (P Q : Matrix (Option (Fin 3)) (Option (Fin 3)) ℂ) a b,
        (P + Q) a b = P a b + Q a b := fun _ _ _ _ => rfl
    have hms : ∀ (c : ℂ) (P : Matrix (Option (Fin 3)) (Option (Fin 3)) ℂ) a b,
        (c • P) a b = c * P a b := fun _ _ _ _ => rfl
    have hsn : ∀ a : Fin 3, (some a = (none : Option (Fin 3))) ↔ False := fun _ => by simp
    have hns : ∀ a : Fin 3, ((none : Option (Fin 3)) = some a) ↔ False := fun _ => by simp
    try simp_rw [hma]
    try simp_rw [hms]
    dsimp only [midSlice1]
    cases x with
    | none => cases y with
      | none => norm_num [hsn, hns]
      | some v => fin_cases v <;> norm_num [hsn, hns, Option.some.injEq, Fin.ext_iff]
    | some u => cases y with
      | none => fin_cases u <;> norm_num [hsn, hns, Option.some.injEq, Fin.ext_iff]
      | some v => fin_cases u <;> fin_cases v <;>
          norm_num [hsn, hns, Option.some.injEq, Fin.ext_iff]

private lemma midSlice_gamma_sum {M : Type*} [AddCommGroup M] [Module ℂ M]
    (F : Bool → Fin 5 → M) (b₁ b₂ : Bool) (k₁ k₂ : Fin 5) :
    (∑ c, ∑ r, (gammaG2 (.mid b₁ k₁) (.mid b₂ k₂) (.mid c r) : ℂ) • F c r) =
      if b₂ = endGenG2 b₁ k₁ then
        ∑ r : Fin 5, (if verlindeG2 k₁ k₂ r = true then (1 : ℂ) else 0) • F b₁ r
      else 0 := by
  by_cases hj : b₂ = endGenG2 b₁ k₁
  · subst hj; rw [if_pos rfl, Fintype.sum_bool]
    have hg : ∀ (c : Bool) (r : Fin 5),
        gammaG2 (.mid b₁ k₁) (.mid (endGenG2 b₁ k₁) k₂) (.mid c r) =
          if c = b₁ ∧ verlindeG2 k₁ k₂ r = true then 1 else 0 := fun c r => by
      cases b₁ <;> cases c <;> fin_cases k₁ <;> fin_cases k₂ <;> fin_cases r <;> rfl
    cases b₁ <;> simp [hg]
  · rw [if_neg hj]
    have hg : ∀ (c : Bool) (r : Fin 5),
        gammaG2 (.mid b₁ k₁) (.mid b₂ k₂) (.mid c r) = 0 := fun c r => by simp [gammaG2, hj]
    simp [hg]

private lemma midSlice1_mul (b₁ b₂ : Bool) (k₁ k₂ : Fin 5) :
    midSlice1 b₁ k₁ * midSlice1 b₂ k₂ =
      ∑ c, ∑ r, (gammaG2 (.mid b₁ k₁) (.mid b₂ k₂) (.mid c r) : ℂ) • midSlice1 c r := by
  rw [midSlice_gamma_sum]
  by_cases hj : b₂ = endGenG2 b₁ k₁
  · subst hj; rw [if_pos rfl]
    rcases midSlice1_canon_mul with
      ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13⟩
    let w0 : Bool → Fin 5 → ℤ
      | false, 0 => 1 | false, 2 => 2 | false, 4 => 1
      | true, 0 => 1 | true, 4 => 1 | _, _ => 0
    let w1 : Bool → Fin 5 → ℤ
      | false, 1 => 1 | false, 3 => 1 | true, 1 => 1 | true, 3 => 1 | _, _ => 0
    let w2 : Bool → Fin 5 → ℤ
      | true, 2 => 1 | _, _ => 0
    let B0 : Bool → Matrix (Option (Fin 3)) (Option (Fin 3)) ℂ
      | false => midSlice1 false 0 | true => midSlice1 true 0
    let B1 : Bool → Matrix (Option (Fin 3)) (Option (Fin 3)) ℂ
      | false => midSlice1 false 1 | true => midSlice1 true 1
    have hdec : ∀ c r, midSlice1 c r = (w0 c r : ℂ) • B0 c + (w1 c r : ℂ) • B1 c +
        (w2 c r : ℂ) • midSlice1 true 2 := fun c r => by
      rw [midSlice1_eq_canon c r]; cases c <;> fin_cases r <;> simp [w0, w1, w2, B0, B1]
    have hsum :
        (∑ r : Fin 5, (if verlindeG2 k₁ k₂ r = true then (1 : ℂ) else 0) • midSlice1 b₁ r) =
        ((∑ r : Fin 5, if verlindeG2 k₁ k₂ r = true then w0 b₁ r else 0 : ℤ) : ℂ) • B0 b₁ +
        ((∑ r : Fin 5, if verlindeG2 k₁ k₂ r = true then w1 b₁ r else 0 : ℤ) : ℂ) • B1 b₁ +
        ((∑ r : Fin 5, if verlindeG2 k₁ k₂ r = true then w2 b₁ r else 0 : ℤ) : ℂ) •
          midSlice1 true 2 := by
      have hs : ∀ (w : Fin 5 → ℤ) (M : Matrix (Option (Fin 3)) (Option (Fin 3)) ℂ),
          (∑ r : Fin 5, (if verlindeG2 k₁ k₂ r = true then (1 : ℂ) else 0) • (w r : ℂ) • M) =
            ((∑ r : Fin 5, if verlindeG2 k₁ k₂ r = true then w r else 0 : ℤ) : ℂ) • M :=
        fun w M => by
          rw [Int.cast_sum, Finset.sum_smul]; refine Finset.sum_congr rfl fun r _ => ?_
          cases verlindeG2 k₁ k₂ r <;> simp
      rw [← hs (w0 b₁) (B0 b₁), ← hs (w1 b₁) (B1 b₁), ← hs (w2 b₁) (midSlice1 true 2),
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => by rw [hdec, smul_add, smul_add]
    rw [hsum]
    have hprod : midSlice1 b₁ k₁ * midSlice1 (endGenG2 b₁ k₁) k₂ =
        ((if b₁ = false then
            w0 false k₁ * w0 (endGenG2 false k₁) k₂ + 3 * w1 false k₁ * w1 (endGenG2 false k₁) k₂
          else
            w0 true k₁ * w0 (endGenG2 true k₁) k₂ + w1 true k₁ * w1 (endGenG2 true k₁) k₂ +
            2 * w2 true k₁ * w2 (endGenG2 true k₁) k₂ : ℤ) : ℂ) • B0 b₁ +
        ((if b₁ = false then
            w0 false k₁ * w1 (endGenG2 false k₁) k₂ + w1 false k₁ * w0 (endGenG2 false k₁) k₂ +
            2 * w1 false k₁ * w2 (endGenG2 false k₁) k₂
          else
            w1 true k₁ * w0 (endGenG2 true k₁) k₂ + w0 true k₁ * w1 (endGenG2 true k₁) k₂ +
            2 * w2 true k₁ * w1 (endGenG2 true k₁) k₂ : ℤ) : ℂ) • B1 b₁ +
        ((if b₁ = false then 0
          else
            w1 true k₁ * w1 (endGenG2 true k₁) k₂ + w0 true k₁ * w2 (endGenG2 true k₁) k₂ +
            w2 true k₁ * w0 (endGenG2 true k₁) k₂ +
            w2 true k₁ * w2 (endGenG2 true k₁) k₂ : ℤ) : ℂ) • midSlice1 true 2 := by
      have hz1 : ∀ b r, endGenG2 b r = false → w2 false k₂ = 0 := fun _ _ _ => rfl
      have _ := hz1
      cases b₁
      · cases he : endGenG2 false k₁
        · have hw1 : w1 false k₁ = 0 := by revert he; fin_cases k₁ <;> decide
          rw [hdec false k₁, hdec false k₂, hw1]; dsimp [B0, B1, w2]
          simp only [Int.cast_zero, zero_smul, add_zero, mul_add,
            Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, p1, p2]
          module
        · have hw0 : w0 false k₁ = 0 := by revert he; fin_cases k₁ <;> decide
          rw [hdec false k₁, hdec true k₂, hw0]; dsimp [B0, B1, w2]
          simp only [Int.cast_zero, zero_smul, zero_add, add_zero, mul_add,
            Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, p3, p4, p5,
            Int.cast_add, Int.cast_mul, Int.cast_ofNat]; module
      · cases he : endGenG2 true k₁
        · have hw0 : w0 true k₁ = 0 := by revert he; fin_cases k₁ <;> decide
          have hw2 : w2 true k₁ = 0 := by revert he; fin_cases k₁ <;> decide
          rw [hdec true k₁, hdec false k₂, hw0, hw2]; dsimp [B0, B1, w2]
          simp only [Int.cast_zero, zero_smul, zero_add, add_zero, mul_add,
            Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, p6, p7, smul_add]
          module
        · have hw1 : w1 true k₁ = 0 := by revert he; fin_cases k₁ <;> decide
          rw [hdec true k₁, hdec true k₂, hw1]; dsimp [B0, B1]
          simp only [Int.cast_zero, zero_smul, add_zero, add_mul, mul_add,
            Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
            p8, p9, p10, p11, p12, p13, smul_add, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
          module
    rw [hprod]
    have e0 : (if b₁ = false then
          w0 false k₁ * w0 (endGenG2 false k₁) k₂ + 3 * w1 false k₁ * w1 (endGenG2 false k₁) k₂
        else w0 true k₁ * w0 (endGenG2 true k₁) k₂ + w1 true k₁ * w1 (endGenG2 true k₁) k₂ +
          2 * w2 true k₁ * w2 (endGenG2 true k₁) k₂) =
        ∑ r : Fin 5, if verlindeG2 k₁ k₂ r = true then w0 b₁ r else 0 := by
      cases b₁ <;> fin_cases k₁ <;> fin_cases k₂ <;> decide
    have e1 : (if b₁ = false then
          w0 false k₁ * w1 (endGenG2 false k₁) k₂ + w1 false k₁ * w0 (endGenG2 false k₁) k₂ +
          2 * w1 false k₁ * w2 (endGenG2 false k₁) k₂
        else w1 true k₁ * w0 (endGenG2 true k₁) k₂ + w0 true k₁ * w1 (endGenG2 true k₁) k₂ +
          2 * w2 true k₁ * w1 (endGenG2 true k₁) k₂) =
        ∑ r : Fin 5, if verlindeG2 k₁ k₂ r = true then w1 b₁ r else 0 := by
      cases b₁ <;> fin_cases k₁ <;> fin_cases k₂ <;> decide
    have e2 : (if b₁ = false then (0 : ℤ)
        else w1 true k₁ * w1 (endGenG2 true k₁) k₂ + w0 true k₁ * w2 (endGenG2 true k₁) k₂ +
          w2 true k₁ * w0 (endGenG2 true k₁) k₂ + w2 true k₁ * w2 (endGenG2 true k₁) k₂) =
        ∑ r : Fin 5, if verlindeG2 k₁ k₂ r = true then w2 b₁ r else 0 := by
      cases b₁ <;> fin_cases k₁ <;> fin_cases k₂ <;> decide
    rw [e0, e1, e2]
  · rw [if_neg hj]; refine Matrix.ext fun x y => ?_
    rw [Matrix.mul_apply, Matrix.zero_apply]; refine Finset.sum_eq_zero fun z _ => ?_
    have hcol : ∀ z, midSlice1 b₁ k₁ x z ≠ 0 → (z ≠ none ↔ endGenG2 b₁ k₁ = true) :=
      fun z hz => by
        cases b₁ <;> fin_cases k₁ <;> cases z <;> cases x <;>
          (dsimp only [midSlice1] at hz; simp_all [endGenG2])
    have hrow : ∀ z, midSlice1 b₂ k₂ z y ≠ 0 → (z ≠ none ↔ b₂ = true) :=
      fun z hz => by
        cases b₂ <;> fin_cases k₂ <;> cases z <;> cases y <;>
          (dsimp only [midSlice1] at hz; simp_all)
    by_cases h1 : midSlice1 b₁ k₁ x z = 0
    · rw [h1, zero_mul]
    · by_cases h2 : midSlice1 b₂ k₂ z y = 0
      · rw [h2, mul_zero]
      · exact False.elim (hj (Bool.eq_iff_iff.mpr ((hrow z h2).symm.trans (hcol z h1))))

private lemma midSlice_mul (b₁ b₂ : Bool) (k₁ k₂ : Fin 5) :
    midSlice1 b₁ k₁ * midSlice1 b₂ k₂ =
      (∑ c, ∑ r, (gammaG2 (.mid b₁ k₁) (.mid b₂ k₂) (.mid c r) : ℂ) • midSlice1 c r) ∧
    midSlice2 b₁ k₁ * midSlice2 b₂ k₂ =
      (∑ c, ∑ r, (gammaG2 (.mid b₁ k₁) (.mid b₂ k₂) (.mid c r) : ℂ) • midSlice2 c r) ∧
    midSlice3 b₁ k₁ * midSlice3 b₂ k₂ =
      (∑ c, ∑ r, (gammaG2 (.mid b₁ k₁) (.mid b₂ k₂) (.mid c r) : ℂ) * midSlice3 c r) := by
  refine ⟨midSlice1_mul b₁ b₂ k₁ k₂, ?_, ?_⟩
  · rw [midSlice_gamma_sum]
    let s2 : Fin 5 → ℤ | 0 => 1 | 1 => 1 | 2 => 0 | 3 => -1 | 4 => -1
    let E2 (u v : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
      fun i j => if i = (if u then 1 else 0) ∧ j = (if v then 1 else 0) then 1 else 0
    have h2e : ∀ c r, midSlice2 c r = (s2 r : ℂ) • E2 c (endGenG2 c r) := fun c r =>
      Matrix.ext fun i j => by
        change midSlice2 c r i j = (s2 r : ℂ) * E2 c (endGenG2 c r) i j
        cases c <;> fin_cases r <;> fin_cases i <;> fin_cases j <;>
          simp [midSlice2, s2, E2, endGenG2]
    have hbm : ∀ u v w, E2 u v * E2 v w = E2 u w := fun u v w => Matrix.ext fun i j => by
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      cases u <;> cases v <;> cases w <;> fin_cases i <;> fin_cases j <;> simp [E2]
    have hbm0 : ∀ u v v' w, v' ≠ v → E2 u v * E2 v' w = 0 := fun u v v' w hne =>
      Matrix.ext fun i j => by
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        cases u <;> cases v <;> cases v' <;> cases w <;> fin_cases i <;> fin_cases j <;>
          first | exact False.elim (hne rfl) | simp [E2]
    by_cases hj : b₂ = endGenG2 b₁ k₁
    · subst hj; rw [if_pos rfl, h2e b₁ k₁, h2e (endGenG2 b₁ k₁) k₂,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hbm, smul_smul]
      have hre : ∀ r, (if verlindeG2 k₁ k₂ r = true then (1 : ℂ) else 0) • midSlice2 b₁ r =
          ((if verlindeG2 k₁ k₂ r = true then s2 r else 0 : ℤ) : ℂ) •
            E2 b₁ (endGenG2 (endGenG2 b₁ k₁) k₂) := fun r => by
        by_cases hv : verlindeG2 k₁ k₂ r = true
        · have hend : endGenG2 b₁ r = endGenG2 (endGenG2 b₁ k₁) k₂ := by
            cases b₁ <;> fin_cases k₁ <;> fin_cases k₂ <;> fin_cases r <;>
              first | exact absurd hv (by decide) | rfl
          rw [if_pos hv, if_pos hv, one_smul, h2e, hend]
        · simp [hv]
      simp_rw [hre, ← Finset.sum_smul, ← Int.cast_sum, ← Int.cast_mul]
      exact congrArg (fun n : ℤ => (n : ℂ) • _) (by fin_cases k₁ <;> fin_cases k₂ <;> decide)
    · rw [if_neg hj, h2e b₁ k₁, h2e b₂ k₂, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        hbm0 _ _ _ _ hj, smul_zero, smul_zero]
  · let s3 : Bool → Fin 5 → ℤ
      | false, 0 => 1 | false, 2 => -1 | false, 4 => 1 | _, _ => 0
    have h3e : ∀ c r, midSlice3 c r = (s3 c r : ℂ) := fun c r => by
      cases c <;> fin_cases r <;> simp [midSlice3, s3]
    have hcn : ∀ n : ℕ, (n : ℂ) = ((n : ℤ) : ℂ) := fun n => (Int.cast_natCast n).symm
    simp_rw [h3e, hcn, ← Int.cast_mul, ← Int.cast_sum]
    exact congrArg (Int.cast : ℤ → ℂ)
      (by cases b₁ <;> cases b₂ <;> fin_cases k₁ <;> fin_cases k₂ <;> decide)

private lemma midSlice_inj {α : Bool → Fin 5 → ℂ}
    (h1 : (∑ c, ∑ r, α c r • midSlice1 c r) = 0) (h2 : (∑ c, ∑ r, α c r • midSlice2 c r) = 0)
    (h3 : (∑ c, ∑ r, α c r * midSlice3 c r) = 0) : α = 0 := by
  have q00 := congrFun (congrFun h1 none) none; have q01 := congrFun (congrFun h1 none) (some 0)
  have q10 := congrFun (congrFun h1 (some 0)) none
  have q11 := congrFun (congrFun h1 (some 0)) (some 0)
  have q12 := congrFun (congrFun h1 (some 0)) (some 1)
  have r00 := congrFun (congrFun h2 0) 0; have r01 := congrFun (congrFun h2 0) 1
  have r10 := congrFun (congrFun h2 1) 0; have r11 := congrFun (congrFun h2 1) 1
  have hms : ∀ {n : Type} (c : ℂ) (M : Matrix n n ℂ) x y, (c • M) x y = c * M x y :=
    fun _ _ _ _ => rfl
  simp_rw [Matrix.sum_apply, hms, Fintype.sum_bool, Fin.sum_univ_five]
    at q00 q01 q10 q11 q12 r00 r01 r10 r11 h3
  dsimp only [Matrix.zero_apply, midSlice1, midSlice2, midSlice3]
    at q00 q01 q10 q11 q12 r00 r01 r10 r11 h3
  have hsn : ∀ a : Fin 3, (some a = (none : Option (Fin 3))) ↔ False := fun _ => by simp
  have hns : ∀ a : Fin 3, ((none : Option (Fin 3)) = some a) ↔ False := fun _ => by simp
  norm_num [hsn, hns, Option.some.injEq, Fin.ext_iff] at q00 q01 q10 q11 q12 r00 r01 r10 r11 h3
  have h6 : (6 : ℂ) ≠ 0 := by norm_num
  have h3n : (3 : ℂ) ≠ 0 := by norm_num
  have h2n : (2 : ℂ) ≠ 0 := by norm_num
  have ef0 : α false 0 = 0 := mul_left_cancel₀ h6 (by linear_combination q00 + 3 * r00 + 2 * h3)
  have ef1 : α false 1 = 0 := mul_left_cancel₀ h2n (by linear_combination q01 + r01)
  have ef2 : α false 2 = 0 := mul_left_cancel₀ h3n (by linear_combination q00 - h3)
  have ef3 : α false 3 = 0 := mul_left_cancel₀ h2n (by linear_combination q01 - r01)
  have ef4 : α false 4 = 0 := mul_left_cancel₀ h6 (by linear_combination q00 - 3 * r00 + 2 * h3)
  have et0 : α true 0 = 0 := mul_left_cancel₀ h2n (by linear_combination q11 + r11)
  have et1 : α true 1 = 0 := mul_left_cancel₀ h2n (by linear_combination q10 + r10)
  have et3 : α true 3 = 0 := mul_left_cancel₀ h2n (by linear_combination q10 - r10)
  have et4 : α true 4 = 0 := mul_left_cancel₀ h2n (by linear_combination q11 - r11)
  funext c r; cases c <;> fin_cases r
  exacts [ef0, ef1, ef2, ef3, ef4, et0, et1, q12, et3, et4]

private lemma weylG2_sum_split (F : WeylG2 → ℂ) :
    (∑ w, F w) = F .one + F .w0 + ∑ b : Bool, ∑ k : Fin 5, F (.mid b k) := by
  have hu : (Finset.univ : Finset WeylG2) = insert .one (insert .w0 (Finset.univ.map
    ⟨fun p : Bool × Fin 5 => .mid p.1 p.2,
      fun _ _ h => Prod.ext (WeylG2.mid.inj h).1 (WeylG2.mid.inj h).2⟩)) := by
    ext w; cases w with
    | one => simp
    | w0 => simp
    | mid b k => simp only [Finset.mem_univ, Finset.mem_insert, reduceCtorEq, false_or,
        Finset.mem_map, true_and]
                 exact ⟨fun _ => ⟨(b, k), rfl⟩, fun _ => trivial⟩
  rw [hu, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_map,
    Fintype.sum_prod_type, add_assoc]; rfl

private lemma asympMulG2_mid (f g : AsymptoticHeckeG2) (c : Bool) (r : Fin 5) :
    asympMulG2 f g (.mid c r) = ∑ b₁, ∑ k₁, ∑ b₂, ∑ k₂,
      f (.mid b₁ k₁) * g (.mid b₂ k₂) * (gammaG2 (.mid b₁ k₁) (.mid b₂ k₂) (.mid c r) : ℂ) := by
  unfold asympMulG2; rw [weylG2_sum_split]
  simp [weylG2_sum_split (fun y => _ * g y * _), gammaG2]

private lemma sum4_reorder {M : Type*} [AddCommMonoid M]
    (T : Bool → Fin 5 → Bool → Fin 5 → Bool → Fin 5 → M) :
    (∑ c, ∑ r, ∑ b₁, ∑ k₁, ∑ b₂, ∑ k₂, T b₁ k₁ b₂ k₂ c r) =
    (∑ b₁, ∑ k₁, ∑ b₂, ∑ k₂, ∑ c, ∑ r, T b₁ k₁ b₂ k₂ c r) := by
  have h1 : ∀ c, (∑ r, ∑ b₁, ∑ k₁, ∑ b₂, ∑ k₂, T b₁ k₁ b₂ k₂ c r) =
      ∑ b₁, ∑ k₁, ∑ b₂, ∑ k₂, ∑ r, T b₁ k₁ b₂ k₂ c r := fun c => by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b₂ _ => Finset.sum_comm
  simp_rw [h1]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b₁ _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k₁ _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b₂ _ => ?_
  rw [Finset.sum_comm]

lemma asympG2_assoc (a b c : AsymptoticHeckeG2) :
    asympMulG2 (asympMulG2 a b) c = asympMulG2 a (asympMulG2 b c) := by
  let S1 (f : AsymptoticHeckeG2) := ∑ i, ∑ k, f (.mid i k) • midSlice1 i k
  let S2 (f : AsymptoticHeckeG2) := ∑ i, ∑ k, f (.mid i k) • midSlice2 i k
  let S3 (f : AsymptoticHeckeG2) := ∑ i, ∑ k, f (.mid i k) * midSlice3 i k
  have hS1 : ∀ f g, S1 (asympMulG2 f g) = S1 f * S1 g := fun f g => by
    dsimp only [S1]; simp_rw [asympMulG2_mid, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm,
      (midSlice_mul _ _ _ _).1, Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact sum4_reorder _
  have hS2 : ∀ f g, S2 (asympMulG2 f g) = S2 f * S2 g := fun f g => by
    dsimp only [S2]; simp_rw [asympMulG2_mid, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm,
      (midSlice_mul _ _ _ _).2.1, Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact sum4_reorder _
  have hS3 : ∀ f g, S3 (asympMulG2 f g) = S3 f * S3 g := fun f g => by
    dsimp only [S3]; simp_rw [asympMulG2_mid, Finset.sum_mul, Finset.mul_sum]
    have hsc : ∀ (x y : ℂ) (b₁ b₂ : Bool) (k₁ k₂ : Fin 5),
        x * y * (∑ c, ∑ r, (gammaG2 (.mid b₁ k₁) (.mid b₂ k₂) (.mid c r) : ℂ) * midSlice3 c r) =
          (x * midSlice3 b₁ k₁) * (y * midSlice3 b₂ k₂) := fun x y b₁ b₂ k₁ k₂ => by
      rw [← (midSlice_mul b₁ b₂ k₁ k₂).2.2]; ring
    refine (sum4_reorder _).trans (Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun k₁ _ =>
      Finset.sum_congr rfl fun b₂ _ => Finset.sum_congr rfl fun k₂ _ => ?_)
    have hpull : (∑ i, ∑ j, f (.mid b₁ k₁) * g (.mid b₂ k₂) *
          (gammaG2 (.mid b₁ k₁) (.mid b₂ k₂) (.mid i j) : ℂ) * midSlice3 i j) =
        f (.mid b₁ k₁) * g (.mid b₂ k₂) * ∑ i, ∑ j,
          (gammaG2 (.mid b₁ k₁) (.mid b₂ k₂) (.mid i j) : ℂ) * midSlice3 i j := by
      simp_rw [Finset.mul_sum, mul_assoc]
    rw [hpull]; exact hsc _ _ _ _ _ _
  have hdiff : (fun i k => asympMulG2 (asympMulG2 a b) c (.mid i k) -
      asympMulG2 a (asympMulG2 b c) (.mid i k)) = 0 := midSlice_inj
    (by simp only [sub_smul, Finset.sum_sub_distrib]; change S1 _ - S1 _ = 0
        rw [hS1, hS1, hS1, hS1, mul_assoc, sub_self])
    (by simp only [sub_smul, Finset.sum_sub_distrib]; change S2 _ - S2 _ = 0
        rw [hS2, hS2, hS2, hS2, mul_assoc, sub_self])
    (by simp only [sub_mul, Finset.sum_sub_distrib]; change S3 _ - S3 _ = 0
        rw [hS3, hS3, hS3, hS3, mul_assoc, sub_self])
  have he0 : ∀ f g, asympMulG2 f g .one = f .one * g .one := fun f g => by
    unfold asympMulG2; rw [weylG2_sum_split]
    simp [weylG2_sum_split (fun y => _ * g y * _), gammaG2]
  have he6 : ∀ f g, asympMulG2 f g .w0 = f .w0 * g .w0 := fun f g => by
    unfold asympMulG2; rw [weylG2_sum_split]
    simp [weylG2_sum_split (fun y => _ * g y * _), gammaG2]
  funext z; cases z with
  | one => rw [he0, he0, he0, he0, mul_assoc]
  | w0 => rw [he6, he6, he6, he6, mul_assoc]
  | mid i k => exact sub_eq_zero.mp (congrFun (congrFun hdiff i) k)

lemma asympG2_one_mul (a : AsymptoticHeckeG2) : asympMulG2 asympOneG2 a = a := by
  funext z; unfold asympMulG2; rw [Finset.sum_comm]
  have h1 : ∀ y : WeylG2, (∑ x, asympOneG2 x * a y * (gammaG2 x y z : ℂ)) =
      if y = z then a z else 0 := fun y => by
    rw [weylG2_sum_split]; simp only [Fintype.sum_bool, Fin.sum_univ_five, asympOneG2, zero_mul,
      one_mul, add_zero]
    cases y with
    | one => cases z <;> simp [gammaG2]
    | w0 => cases z <;> simp [gammaG2]
    | mid b k => cases z with
      | one => simp [gammaG2] | w0 => simp [gammaG2]
      | mid c r => cases b <;> cases c <;> fin_cases k <;> fin_cases r <;>
          simp [gammaG2, endGenG2, verlindeG2]
  simp [h1]

lemma asympG2_mul_one (a : AsymptoticHeckeG2) : asympMulG2 a asympOneG2 = a := by
  funext z; unfold asympMulG2
  have h1 : ∀ x : WeylG2, (∑ y, a x * asympOneG2 y * (gammaG2 x y z : ℂ)) =
      if x = z then a z else 0 := fun x => by
    rw [weylG2_sum_split]; simp only [Fintype.sum_bool, Fin.sum_univ_five, asympOneG2, mul_zero,
      zero_mul, mul_one, add_zero]
    cases x with
    | one => cases z <;> simp [gammaG2]
    | w0 => cases z <;> simp [gammaG2]
    | mid b k => cases z with
      | one => simp [gammaG2] | w0 => simp [gammaG2]
      | mid c r => cases b <;> cases c <;> fin_cases k <;> fin_cases r <;>
          simp [gammaG2, endGenG2, verlindeG2]
  simp [h1]

lemma asympG2_add_r (a b c : AsymptoticHeckeG2) :
    asympMulG2 a (b + c) = asympMulG2 a b + asympMulG2 a c := funext fun z => by
  change (∑ x, ∑ y, a x * (b y + c y) * _) = (∑ x, _) + ∑ x, _
  simp_rw [mul_add, add_mul, Finset.sum_add_distrib]

lemma asympG2_add_l (a b c : AsymptoticHeckeG2) :
    asympMulG2 (a + b) c = asympMulG2 a c + asympMulG2 b c := funext fun z => by
  change (∑ x, ∑ y, (a x + b x) * c y * _) = (∑ x, _) + ∑ x, _
  simp_rw [add_mul, Finset.sum_add_distrib]

lemma asympG2_zero_l (a : AsymptoticHeckeG2) : asympMulG2 0 a = 0 :=
  funext fun _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
    change 0 * _ * _ = 0; ring

lemma asympG2_zero_r (a : AsymptoticHeckeG2) : asympMulG2 a 0 = 0 :=
  funext fun _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
    change _ * 0 * _ = 0; ring

noncomputable instance instRingAsympG2 : Ring AsymptoticHeckeG2 :=
  { instAddCommGroupAsympG2 with
    mul := asympMulG2, one := asympOneG2, mul_assoc := asympG2_assoc,
    one_mul := asympG2_one_mul, mul_one := asympG2_mul_one, left_distrib := asympG2_add_r,
    right_distrib := asympG2_add_l, zero_mul := asympG2_zero_l, mul_zero := asympG2_zero_r }

lemma asympG2_smul_l (c : ℂ) (a b : AsymptoticHeckeG2) :
    c • asympMulG2 a b = asympMulG2 (c • a) b := funext fun z => by
  change c * ∑ x, _ = ∑ x, ∑ y, c * a x * b y * _
  simp_rw [Finset.mul_sum, mul_assoc]

lemma asympG2_smul_r (c : ℂ) (a b : AsymptoticHeckeG2) :
    c • asympMulG2 a b = asympMulG2 a (c • b) := funext fun z => by
  change c * ∑ x, _ = ∑ x, ∑ y, a x * (c * b y) * _
  simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

noncomputable instance instAlgebraAsympG2 : Algebra ℂ AsymptoticHeckeG2 :=
  Algebra.ofModule (fun c a b => (asympG2_smul_l c a b).symm)
    (fun c a b => (asympG2_smul_r c a b).symm)

private lemma asymp_add_apply (f g : AsymptoticHeckeG2) (z : WeylG2) :
    (f + g) z = f z + g z := rfl
private lemma asymp_sub_apply (f g : AsymptoticHeckeG2) (z : WeylG2) :
    (f - g) z = f z - g z := rfl
private lemma asymp_neg_apply (f : AsymptoticHeckeG2) (z : WeylG2) : (-f) z = -f z := rfl
private lemma asymp_smul_apply (c : ℂ) (f : AsymptoticHeckeG2) (z : WeylG2) :
    (c • f) z = c * f z := rfl

private lemma tBasisG2_val (w z : WeylG2) :
    tBasisG2 w z = if decide (z = w) = true then 1 else 0 := by
  unfold tBasisG2; by_cases h : z = w <;> simp [h]

/-- Multiplication `t_x * t_y = ∑_z γ_{x, y, z⁻¹} t_z` and unit
`1_J = t_1 + t_{s_1} + t_{s_2} + t_{w_0}` in `J(W(G_2))`. -/
theorem tBasisG2_mul_and_one :
    (∀ x y : WeylG2, tBasisG2 x * tBasisG2 y = ∑ z, (gammaG2 x y z : ℂ) • tBasisG2 z) ∧
    (1 : AsymptoticHeckeG2) =
      tBasisG2 .one + tBasisG2 (sGenG2 false) + tBasisG2 (sGenG2 true) + tBasisG2 .w0 := by
  refine ⟨fun x y => funext fun w => ?_, funext fun w => ?_⟩
  · change (∑ u, ∑ v, tBasisG2 x u * tBasisG2 y v * (gammaG2 u v w : ℂ)) =
      ∑ z, (gammaG2 x y z : ℂ) * tBasisG2 z w
    simp [tBasisG2]
  · change asympOneG2 w = tBasisG2 .one w + tBasisG2 (.mid false 0) w +
      tBasisG2 (.mid true 0) w + tBasisG2 .w0 w
    cases w with
    | one => simp [asympOneG2, tBasisG2] | w0 => simp [asympOneG2, tBasisG2]
    | mid b k => cases b <;> fin_cases k <;> simp [asympOneG2, tBasisG2]

/-- Canonical `S_3`-action on `X_{G_2} = Option (Fin 3)` (`|X_{G_2}| = 4`). -/
instance instMulActionSym3Option : MulAction (Equiv.Perm (Fin 3)) (Option (Fin 3)) where
  smul σ x := x.map σ
  one_smul x := Option.casesOn x rfl fun _ => rfl
  mul_smul _ _ x := Option.casesOn x rfl fun _ => rfl

lemma cellZeroProj_mul (a b : AsymptoticHeckeG2) :
    asympMulG2 a b .one = a .one * b .one := by
  unfold asympMulG2; simp [weylG2_sum_split, gammaG2]

lemma cellTopProj_mul (a b : AsymptoticHeckeG2) :
    asympMulG2 a b .w0 = a .w0 * b .w0 := by
  unfold asympMulG2; simp [weylG2_sum_split, gammaG2]

/-- Cell projection `J(W(G_2)) →ₐ[ℂ] ℂ` onto `J_{c_0} = ℂ t_1` (`a = 0`, sign module `ε`). -/
noncomputable def cellZeroAlgHomG2 : @AlgHom ℂ AsymptoticHeckeG2 ℂ _ instRingAsympG2.toSemiring _ instAlgebraAsympG2 _ where
  toFun a := a .one
  map_one' := rfl
  map_mul' := cellZeroProj_mul
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' := mul_one

/-- Cell projection `J(W(G_2)) →ₐ[ℂ] ℂ` onto `J_{c_6} = ℂ t_{w_0}` (`a = 6`, trivial module `1`). -/
noncomputable def cellTopAlgHomG2 : @AlgHom ℂ AsymptoticHeckeG2 ℂ _ instRingAsympG2.toSemiring _ instAlgebraAsympG2 _ where
  toFun a := a .w0
  map_one' := rfl
  map_mul' := cellTopProj_mul
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' := mul_one

theorem s3Sign_one (K : Subgroup (Equiv.Perm (Fin 3))) :
    ((Equiv.Perm.sign (1 : ↥K).1 : ℤ) : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ) = 1 :=
  (congrArg (fun u : ℤˣ => ((u : ℤ) : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) Equiv.Perm.sign.map_one).trans
    ((congrArg (· • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) Int.cast_one).trans (one_smul ℂ _))
theorem s3Sign_mul (K : Subgroup (Equiv.Perm (Fin 3))) (g₁ g₂ : ↥K) :
    ((Equiv.Perm.sign (g₁ * g₂).1 : ℤ) : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ) =
      (((Equiv.Perm.sign g₁.1 : ℤ) : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) *
      (((Equiv.Perm.sign g₂.1 : ℤ) : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) :=
  (congrArg (fun u : ℤˣ => ((u : ℤ) : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ))
    (Equiv.Perm.sign.map_mul g₁.1 g₂.1)).trans (LinearMap.ext fun z =>
      (congrArg (· * z) ((congrArg (Int.cast : ℤ → ℂ) (Units.val_mul _ _)).trans (Int.cast_mul _ _))).trans
        (mul_assoc _ _ z))
noncomputable def s3SignRep (K : Subgroup (Equiv.Perm (Fin 3))) :
    @ComplexRep ↥K (Subgroup.toGroup K) :=
  @ComplexRep.mk ↥K (Subgroup.toGroup K) ℂ Complex.addCommGroup (@Semiring.toModule ℂ Complex.commRing.toSemiring) (@Module.Finite.self ℂ Complex.commRing.toSemiring)
    (@MonoidHom.mk ↥K (ℂ →ₗ[ℂ] ℂ) (Subgroup.toGroup K).toMulOneClass.toMulOne (@Module.End.instMonoid ℂ ℂ Complex.commRing.toSemiring Complex.addCommGroup.toAddCommMonoid (@Semiring.toModule ℂ Complex.commRing.toSemiring)).toMulOneClass.toMulOne (@OneHom.mk ↥K (ℂ →ₗ[ℂ] ℂ) (Subgroup.toGroup K).toOne (@Module.End.instMonoid ℂ ℂ Complex.commRing.toSemiring Complex.addCommGroup.toAddCommMonoid (@Semiring.toModule ℂ Complex.commRing.toSemiring)).toOne (fun g => @LinearMap.mk ℂ ℂ Complex.commRing.toSemiring Complex.commRing.toSemiring (@RingHom.id ℂ Complex.commRing.toSemiring.toNonAssocSemiring) ℂ ℂ Complex.addCommGroup.toAddCommMonoid Complex.addCommGroup.toAddCommMonoid (@Semiring.toModule ℂ Complex.commRing.toSemiring) (@Semiring.toModule ℂ Complex.commRing.toSemiring) (@AddHom.mk ℂ ℂ Complex.addCommGroup.toAdd Complex.addCommGroup.toAdd (fun z => @HMul.hMul ℂ ℂ ℂ (@instHMul ℂ Complex.commRing.toMul) (@Int.cast ℂ Complex.instIntCast (Equiv.Perm.sign g.1).1) z) (fun x y => mul_add _ x y)) (fun c x => mul_left_comm _ c x)) (s3Sign_one K)) (s3Sign_mul K))

def s3StdVec : Fin 3 → Fin 2 → ℂ | 0 => ![1, 0] | 1 => ![0, 1] | 2 => ![-1, -1]

theorem s3StdAct_add (σ : Equiv.Perm (Fin 3)) (u v : Fin 2 → ℂ) :
    (u + v) 0 • s3StdVec (σ 0) + (u + v) 1 • s3StdVec (σ 1) = (u 0 • s3StdVec (σ 0) + u 1 • s3StdVec (σ 1)) + (v 0 • s3StdVec (σ 0) + v 1 • s3StdVec (σ 1)) :=
  (congrArg₂ (· + ·) (add_smul (u 0) (v 0) _) (add_smul (u 1) (v 1) _)).trans (add_add_add_comm _ _ _ _)
theorem s3StdAct_smul (σ : Equiv.Perm (Fin 3)) (c : ℂ) (v : Fin 2 → ℂ) :
    (c • v) 0 • s3StdVec (σ 0) + (c • v) 1 • s3StdVec (σ 1) = c • (v 0 • s3StdVec (σ 0) + v 1 • s3StdVec (σ 1)) := (congrArg₂ (· + ·) (mul_smul c (v 0) _) (mul_smul c (v 1) _)).trans (smul_add c _ _).symm
noncomputable def s3StdAct (σ : Equiv.Perm (Fin 3)) : @LinearMap ℂ ℂ Complex.commRing.toSemiring Complex.commRing.toSemiring (@RingHom.id ℂ Complex.commRing.toSemiring.toNonAssocSemiring) (Fin 2 → ℂ) (Fin 2 → ℂ) (@Pi.addCommGroup (Fin 2) (fun _ => ℂ) (fun _ => Complex.addCommGroup)).toAddCommMonoid (@Pi.addCommGroup (Fin 2) (fun _ => ℂ) (fun _ => Complex.addCommGroup)).toAddCommMonoid (@Pi.module (Fin 2) (fun _ => ℂ) ℂ Complex.commRing.toSemiring (fun _ => Complex.addCommGroup.toAddCommMonoid) (fun _ => @Semiring.toModule ℂ Complex.commRing.toSemiring)) (@Pi.module (Fin 2) (fun _ => ℂ) ℂ Complex.commRing.toSemiring (fun _ => Complex.addCommGroup.toAddCommMonoid) (fun _ => @Semiring.toModule ℂ Complex.commRing.toSemiring)) := @LinearMap.mk ℂ ℂ Complex.commRing.toSemiring Complex.commRing.toSemiring (@RingHom.id ℂ Complex.commRing.toSemiring.toNonAssocSemiring) (Fin 2 → ℂ) (Fin 2 → ℂ) (@Pi.addCommGroup (Fin 2) (fun _ => ℂ) (fun _ => Complex.addCommGroup)).toAddCommMonoid (@Pi.addCommGroup (Fin 2) (fun _ => ℂ) (fun _ => Complex.addCommGroup)).toAddCommMonoid (@Pi.module (Fin 2) (fun _ => ℂ) ℂ Complex.commRing.toSemiring (fun _ => Complex.addCommGroup.toAddCommMonoid) (fun _ => @Semiring.toModule ℂ Complex.commRing.toSemiring)) (@Pi.module (Fin 2) (fun _ => ℂ) ℂ Complex.commRing.toSemiring (fun _ => Complex.addCommGroup.toAddCommMonoid) (fun _ => @Semiring.toModule ℂ Complex.commRing.toSemiring)) (@AddHom.mk (Fin 2 → ℂ) (Fin 2 → ℂ) (@Pi.addCommGroup (Fin 2) (fun _ => ℂ) (fun _ => Complex.addCommGroup)).toAdd (@Pi.addCommGroup (Fin 2) (fun _ => ℂ) (fun _ => Complex.addCommGroup)).toAdd (fun v => v 0 • s3StdVec (σ 0) + v 1 • s3StdVec (σ 1)) (s3StdAct_add σ)) (s3StdAct_smul σ)

lemma s3StdAct_one : s3StdAct 1 = LinearMap.id := LinearMap.ext fun v => funext fun i => by
  fin_cases i <;> simp [s3StdAct, s3StdVec]

lemma s3StdAct_mul (σ τ : Equiv.Perm (Fin 3)) :
    s3StdAct (σ * τ) = (s3StdAct σ).comp (s3StdAct τ) := LinearMap.ext fun v => by
  have hk : ∀ k : Fin 3, s3StdAct σ (s3StdVec k) = s3StdVec (σ k) := fun k => by
    fin_cases k
    · simp [s3StdAct, s3StdVec]
    · simp [s3StdAct, s3StdVec]
    · refine funext fun j => ?_
      have hs := Equiv.sum_comp σ (fun t : Fin 3 => s3StdVec t j)
      rw [Fin.sum_univ_three, Fin.sum_univ_three] at hs
      have h0 := hs.trans (by fin_cases j <;> norm_num [s3StdVec] : _ = (0 : ℂ))
      change (-1 : ℂ) * s3StdVec (σ 0) j + (-1 : ℂ) * s3StdVec (σ 1) j = s3StdVec (σ 2) j
      linear_combination -h0
  change _ = s3StdAct σ (v 0 • s3StdVec (τ 0) + v 1 • s3StdVec (τ 1))
  rw [map_add, map_smul, map_smul, hk, hk]; rfl

noncomputable def s3StdRep (K : Subgroup (Equiv.Perm (Fin 3))) :
    @ComplexRep ↥K (Subgroup.toGroup K) :=
  @ComplexRep.mk ↥K (Subgroup.toGroup K) (Fin 2 → ℂ)
    (@Pi.addCommGroup (Fin 2) (fun _ => ℂ) (fun _ => Complex.addCommGroup)) (@Pi.module (Fin 2) (fun _ => ℂ) ℂ Complex.commRing.toSemiring (fun _ => Complex.addCommGroup.toAddCommMonoid) (fun _ => @Semiring.toModule ℂ Complex.commRing.toSemiring)) (@Module.Finite.pi ℂ Complex.commRing.toSemiring (Fin 2) (fun _ => ℂ) _ (fun _ => Complex.addCommGroup.toAddCommMonoid) (fun _ => @Semiring.toModule ℂ Complex.commRing.toSemiring) (fun _ => @Module.Finite.self ℂ Complex.commRing.toSemiring))
    (@MonoidHom.mk ↥K ((Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) (Subgroup.toGroup K).toMulOneClass.toMulOne (@Module.End.instMonoid ℂ (Fin 2 → ℂ) Complex.commRing.toSemiring (@Pi.addCommGroup (Fin 2) (fun _ => ℂ) (fun _ => Complex.addCommGroup)).toAddCommMonoid (@Pi.module (Fin 2) (fun _ => ℂ) ℂ Complex.commRing.toSemiring (fun _ => Complex.addCommGroup.toAddCommMonoid) (fun _ => @Semiring.toModule ℂ Complex.commRing.toSemiring))).toMulOneClass.toMulOne
      (@OneHom.mk ↥K ((Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) (Subgroup.toGroup K).toOne (@Module.End.instMonoid ℂ (Fin 2 → ℂ) Complex.commRing.toSemiring (@Pi.addCommGroup (Fin 2) (fun _ => ℂ) (fun _ => Complex.addCommGroup)).toAddCommMonoid (@Pi.module (Fin 2) (fun _ => ℂ) ℂ Complex.commRing.toSemiring (fun _ => Complex.addCommGroup.toAddCommMonoid) (fun _ => @Semiring.toModule ℂ Complex.commRing.toSemiring))).toOne (fun g => s3StdAct g.1) s3StdAct_one) (fun g₁ g₂ => s3StdAct_mul g₁.1 g₂.1))

private lemma oneDim_isIrred {K : Type*} [Group K] (ρ : K →* (ℂ →ₗ[ℂ] ℂ)) :
    (ComplexRep.mk ℂ inferInstance inferInstance inferInstance ρ).IsIrreducible := by
  refine ⟨(inferInstance : Nontrivial ℂ), fun U _ => ?_⟩
  by_cases h : U = ⊥
  · exact Or.inl h
  · refine Or.inr (Submodule.eq_top_iff'.mpr fun (c : ℂ) => ?_)
    rcases Submodule.exists_mem_ne_zero_of_ne_bot h with ⟨u, hu, hu0⟩
    let u₀ : ℂ := u; have hu0' : u₀ ≠ 0 := hu0
    have hm : (c * u₀⁻¹) • u ∈ U := U.smul_mem (c * u₀⁻¹) hu
    have he : (c * u₀⁻¹) • u = c := by
      change (c * u₀⁻¹) * u₀ = c; rw [mul_assoc, inv_mul_cancel₀ hu0', mul_one]
    rwa [he] at hm

private lemma s3StdRep_isIrred (K : Subgroup (Equiv.Perm (Fin 3)))
    (hK : ∀ σ, σ ∈ K) : (s3StdRep K).IsIrreducible := by
  refine ⟨(inferInstance : Nontrivial (Fin 2 → ℂ)), fun (U : Submodule ℂ (Fin 2 → ℂ)) hU => ?_⟩
  by_cases h : U = ⊥
  · exact Or.inl h
  · refine Or.inr (Submodule.eq_top_iff'.mpr fun (w : Fin 2 → ℂ) => ?_)
    rcases Submodule.exists_mem_ne_zero_of_ne_bot h with ⟨u, hu, hu0⟩
    let s01 : ↥K := ⟨Equiv.swap 0 1, hK _⟩; let s12 : ↥K := ⟨Equiv.swap 1 2, hK _⟩
    have h01 : ∀ x : Fin 2 → ℂ, s3StdAct s01.1 x = ![x 1, x 0] := fun x => funext fun i => by
      have a0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := rfl
      have a1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := rfl
      fin_cases i <;> simp [s3StdAct, s01, a0, a1, s3StdVec]
    have h12 : ∀ x : Fin 2 → ℂ, s3StdAct s12.1 x = ![x 0 - x 1, -x 1] := fun x =>
      funext fun i => by
        have a0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := rfl
        have a1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := rfl
        fin_cases i <;> simp [s3StdAct, s12, a0, a1, s3StdVec]; ring
    have hnz : ∃ v : Fin 2 → ℂ, v ∈ U ∧ v 1 ≠ 0 :=
      if h1 : (u : Fin 2 → ℂ) 1 ≠ 0 then ⟨u, hu, h1⟩
      else ⟨s3StdAct s01.1 u, hU s01 u hu, fun h0 => hu0 (funext fun i => by
        rw [h01] at h0; fin_cases i; exacts [h0, not_not.mp h1])⟩
    rcases hnz with ⟨v, hv, hv1⟩
    have he0 : (![1, 0] : Fin 2 → ℂ) ∈ U := by
      by_cases hc : 2 * v 0 - v 1 = 0
      · have hv0 : v 0 = (2 : ℂ)⁻¹ * v 1 :=
          mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (by linear_combination hc)
        have hs : s3StdAct s01.1 v - (2 : ℂ)⁻¹ • v = ((3 / 4 : ℂ) * v 1) • ![1, 0] :=
          funext fun i => by
            rw [Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, h01]
            fin_cases i <;> (dsimp; rw [hv0]; ring)
        have hc' : (3 / 4 : ℂ) * v 1 ≠ 0 := mul_ne_zero (by norm_num) hv1
        have hm : ((3 / 4 : ℂ) * v 1)⁻¹ • (s3StdAct s01.1 v - (2 : ℂ)⁻¹ • v) ∈ U :=
          U.smul_mem _ (U.sub_mem (hU s01 v hv) (U.smul_mem _ hv))
        rwa [hs, smul_smul, inv_mul_cancel₀ hc', one_smul] at hm
      · have hs : v + s3StdAct s12.1 v = (2 * v 0 - v 1) • ![1, 0] := funext fun i => by
          rw [Pi.add_apply, h12]; fin_cases i <;> (dsimp; ring)
        have hm : (2 * v 0 - v 1)⁻¹ • (v + s3StdAct s12.1 v) ∈ U :=
          U.smul_mem _ (U.add_mem hv (hU s12 v hv))
        rwa [hs, smul_smul, inv_mul_cancel₀ hc, one_smul] at hm
    have he1 : (![0, 1] : Fin 2 → ℂ) ∈ U := by
      have hm : s3StdAct s01.1 ![1, 0] ∈ U := hU s01 ![1, 0] he0
      rwa [h01] at hm
    have hw : w = w 0 • ![1, 0] + w 1 • ![0, 1] := funext fun i => by fin_cases i <;> simp
    rw [hw]; exact U.add_mem (U.smul_mem _ he0) (U.smul_mem _ he1)

/-- The `10` irreducible `S_3`-equivariant vector bundles on `X_{G_2} × X_{G_2}` corresponding to
the `10` middle-cell basis elements `t_{mid b k}` of `J(W(G_2))`. -/
noncomputable def g2IrredBundle :
    Bool → Fin 5 → EquivBundle (Equiv.Perm (Fin 3)) (Option (Fin 3) × Option (Fin 3))
  | false, 0 => indBundle (G := Equiv.Perm (Fin 3)) (none, none) (ComplexRep.trivial _)
  | false, 1 => indBundle (G := Equiv.Perm (Fin 3)) (none, some 0) (ComplexRep.trivial _)
  | false, 2 => indBundle (G := Equiv.Perm (Fin 3)) (none, none) (s3StdRep _)
  | false, 3 => indBundle (G := Equiv.Perm (Fin 3)) (none, some 0) (s3SignRep _)
  | false, 4 => indBundle (G := Equiv.Perm (Fin 3)) (none, none) (s3SignRep _)
  | true, 0 => indBundle (G := Equiv.Perm (Fin 3)) (some 0, some 0) (ComplexRep.trivial _)
  | true, 1 => indBundle (G := Equiv.Perm (Fin 3)) (some 0, none) (ComplexRep.trivial _)
  | true, 2 => indBundle (G := Equiv.Perm (Fin 3)) (some 0, some 1) (ComplexRep.trivial _)
  | true, 3 => indBundle (G := Equiv.Perm (Fin 3)) (some 0, none) (s3SignRep _)
  | true, 4 => indBundle (G := Equiv.Perm (Fin 3)) (some 0, some 0) (s3SignRep _)

private lemma g2IrredBundle_isIrred (b : Bool) (k : Fin 5) :
    (g2IrredBundle b k).IsIrreducible := by
  cases b <;> fin_cases k <;> dsimp only [g2IrredBundle] <;> refine indBundle_isIrreducible _ ?_
  any_goals exact oneDim_isIrred _
  exact s3StdRep_isIrred _ fun _ => rfl

private def sym3List : List (Equiv.Perm (Fin 3)) :=
  [1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
   Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1]

private lemma sym3_all (σ : Equiv.Perm (Fin 3)) : σ ∈ sym3List := by
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by intro h; cases h)
  have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by intro h; cases h)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by intro h; cases h)
  have he : ∀ τ : Equiv.Perm (Fin 3), σ 0 = τ 0 → σ 1 = τ 1 → σ 2 = τ 2 → σ = τ :=
    fun τ e0 e1 e2 => Equiv.ext fun i => by fin_cases i <;> assumption
  have hf : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := fun a => by fin_cases a <;> simp
  simp only [sym3List, List.mem_cons]
  rcases hf (σ 0) with e0 | e0 | e0 <;> rcases hf (σ 1) with e1 | e1 | e1 <;>
    rcases hf (σ 2) with e2 | e2 | e2
  any_goals (rw [e0, e1] at h01; exact False.elim (h01 rfl))
  any_goals (rw [e0, e2] at h02; exact False.elim (h02 rfl))
  any_goals (rw [e1, e2] at h12; exact False.elim (h12 rfl))
  · exact Or.inl (he _ e0 e1 e2)
  · exact Or.inr (Or.inr (Or.inr (Or.inl (he _ e0 e1 e2))))
  · exact Or.inr (Or.inl (he _ e0 e1 e2))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (he _ e0 e1 e2)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (he _ e0 e1 e2))))))
  · exact Or.inr (Or.inr (Or.inl (he _ e0 e1 e2)))

private lemma sym3_sum {M : Type*} [AddCommMonoid M] (F : Equiv.Perm (Fin 3) → M) :
    (∑ σ : Equiv.Perm (Fin 3), F σ) = (sym3List.map F).sum := by
  have hnd : sym3List.Nodup := by
    simp only [sym3List, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    have ne : ∀ σ τ : Equiv.Perm (Fin 3), σ 0 ≠ τ 0 ∨ σ 1 ≠ τ 1 → σ ≠ τ := by
      rintro σ τ (h0 | h1) h
      exacts [h0 (Equiv.congr_fun h 0), h1 (Equiv.congr_fun h 1)]
    exact ⟨⟨ne _ _ (Or.inl (by intro h; cases h)), ne _ _ (Or.inl (by intro h; cases h)),
            ne _ _ (Or.inr (by intro h; cases h)), ne _ _ (Or.inl (by intro h; cases h)),
            ne _ _ (Or.inl (by intro h; cases h))⟩,
           ⟨ne _ _ (Or.inl (by intro h; cases h)), ne _ _ (Or.inl (by intro h; cases h)),
            ne _ _ (Or.inr (by intro h; cases h)), ne _ _ (Or.inl (by intro h; cases h))⟩,
           ⟨ne _ _ (Or.inl (by intro h; cases h)), ne _ _ (Or.inl (by intro h; cases h)),
            ne _ _ (Or.inr (by intro h; cases h))⟩,
           ⟨ne _ _ (Or.inl (by intro h; cases h)), ne _ _ (Or.inl (by intro h; cases h))⟩,
           ne _ _ (Or.inl (by intro h; cases h))⟩
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 3))) = sym3List.toFinset := by
    ext σ; simp [sym3_all σ]
  rw [hu, List.sum_toFinset _ hnd]

private lemma g2IrredBundle_fiberTrace (b : Bool) (k : Fin 5) :
    (∀ x y, (g2IrredBundle b k).fiberTrace 1 (x, y) = midSlice1 b k x y) ∧
    (∀ i j : Fin 2,
      let emb : Fin 2 → Option (Fin 3) | 0 => none | 1 => some 2
      (g2IrredBundle b k).fiberTrace (Equiv.swap 0 1) (emb i, emb j) = midSlice2 b k i j) ∧
    (g2IrredBundle b k).fiberTrace (Equiv.swap 0 1 * Equiv.swap 1 2) (none, none) =
      midSlice3 b k := by
  have htc : ∀ {K : Subgroup (Equiv.Perm (Fin 3))} (g : ↥K),
      (ComplexRep.trivial ↥K).character g = 1 := fun _ => by
    change LinearMap.trace ℂ ℂ LinearMap.id = 1
    rw [LinearMap.trace_id, Module.finrank_self, Nat.cast_one]
  have hsc : ∀ {K : Subgroup (Equiv.Perm (Fin 3))} (g : ↥K),
      (s3SignRep K).character g = ((Equiv.Perm.sign g.1 : ℤ) : ℂ) := fun g => by
    change LinearMap.trace ℂ ℂ (((Equiv.Perm.sign g.1 : ℤ) : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) = _
    rw [map_smul, LinearMap.trace_id, Module.finrank_self, Nat.cast_one, smul_eq_mul, mul_one]
  have hrc : ∀ {K : Subgroup (Equiv.Perm (Fin 3))} (g : ↥K), (s3StdRep K).character g =
      (if g.1 0 = 0 then 1 else if g.1 0 = 2 then -1 else 0) +
      (if g.1 1 = 1 then 1 else if g.1 1 = 2 then -1 else 0) := fun g => by
    change LinearMap.trace ℂ (Fin 2 → ℂ) (s3StdAct g.1) = _
    rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 2))]
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, LinearMap.toMatrix_apply,
      Pi.basisFun_apply, Pi.basisFun_repr]
    congr 1
    · change (s3StdAct g.1 (Pi.single 0 1)) 0 = _
      change (1 : ℂ) * s3StdVec (g.1 0) 0 + (0 : ℂ) * s3StdVec (g.1 1) 0 = _
      generalize g.1 0 = a; fin_cases a <;> simp [s3StdVec]
    · change (s3StdAct g.1 (Pi.single 1 1)) 1 = _
      change (0 : ℂ) * s3StdVec (g.1 0) 1 + (1 : ℂ) * s3StdVec (g.1 1) 1 = _
      generalize g.1 1 = a; fin_cases a <;> simp [s3StdVec]
  have hst : ∀ q : Option (Fin 3) × Option (Fin 3),
      (Fintype.card ↥(MulAction.stabilizer (Equiv.Perm (Fin 3)) q) : ℂ) =
        (sym3List.map fun σ => if σ • q = q then (1 : ℂ) else 0).sum := fun q => by
    rw [← sym3_sum]
    have hc : ((Finset.univ.filter fun σ : Equiv.Perm (Fin 3) => σ • q = q).card : ℂ) =
        ∑ σ : Equiv.Perm (Fin 3), if σ • q = q then (1 : ℂ) else 0 := by
      rw [Finset.card_filter, Nat.cast_sum]; exact Finset.sum_congr rfl fun σ _ => by
        by_cases h : σ • q = q <;> simp [h]
    rw [← hc]; congr 1
    exact Finset.card_bij (fun g _ => g.1)
      (fun g _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.2⟩) (fun _ _ _ _ h => Subtype.ext h)
      (fun σ hσ => ⟨⟨σ, (Finset.mem_filter.mp hσ).2⟩, Finset.mem_univ _, rfl⟩)
  have hsv : ∀ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ =
      if σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 0 2 ∨ σ = Equiv.swap 1 2 then -1 else 1 := fun σ => by
    have hm := sym3_all σ; simp only [sym3List, List.mem_cons, List.not_mem_nil, or_false] at hm
    have n01 : (0 : Fin 3) ≠ 1 := by intro h; cases h
    have n02 : (0 : Fin 3) ≠ 2 := by intro h; cases h
    have n12 : (1 : Fin 3) ≠ 2 := by intro h; cases h
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [map_one, if_neg]; rintro (h | h | h)
      · exact absurd (Equiv.congr_fun h 0) (by intro e; cases e)
      · exact absurd (Equiv.congr_fun h 0) (by intro e; cases e)
      · exact absurd (Equiv.congr_fun h 1) (by intro e; cases e)
    · simp [Equiv.Perm.sign_swap n01]
    · simp [Equiv.Perm.sign_swap n02]
    · simp [Equiv.Perm.sign_swap n12]
    · rw [map_mul, Equiv.Perm.sign_swap n01, Equiv.Perm.sign_swap n12, if_neg]
      · rfl
      · rintro (h | h | h)
        · exact absurd (Equiv.congr_fun h 1) (by intro e; cases e)
        · exact absurd (Equiv.congr_fun h 0) (by intro e; cases e)
        · exact absurd (Equiv.congr_fun h 0) (by intro e; cases e)
    · rw [map_mul, Equiv.Perm.sign_swap n12, Equiv.Perm.sign_swap n01, if_neg]
      · rfl
      · rintro (h | h | h)
        · exact absurd (Equiv.congr_fun h 0) (by intro e; cases e)
        · exact absurd (Equiv.congr_fun h 1) (by intro e; cases e)
        · exact absurd (Equiv.congr_fun h 0) (by intro e; cases e)
  have hsp : ∀ (σ : Equiv.Perm (Fin 3)) (p : Option (Fin 3) × Option (Fin 3)),
      σ • p = (p.1.map σ, p.2.map σ) := fun _ _ => rfl
  have hms : ∀ (σ : Equiv.Perm (Fin 3)) (p : Option (Fin 3) × Option (Fin 3)),
      σ ∈ MulAction.stabilizer (Equiv.Perm (Fin 3)) p ↔ (p.1.map σ, p.2.map σ) = p :=
    fun _ _ => Iff.rfl
  have hpe : ∀ σ τ : Equiv.Perm (Fin 3), σ = τ ↔ σ 0 = τ 0 ∧ σ 1 = τ 1 ∧ σ 2 = τ 2 :=
    fun σ τ => ⟨fun h => by simp [h], fun ⟨e0, e1, e2⟩ => Equiv.ext fun i => by
      fin_cases i <;> assumption⟩
  have hft1 : ∀ (q₀ q : Option (Fin 3) × Option (Fin 3))
      (W : ComplexRep ↥(MulAction.stabilizer (Equiv.Perm (Fin 3)) q₀)),
      (indBundle q₀ W).fiberTrace 1 q =
        if ∃ σ : Equiv.Perm (Fin 3), σ • q₀ = q then (W.character 1) else 0 := fun q₀ q W => by
    rw [indBundle_fiberTrace]
    have hsm : ∀ u : Equiv.Perm (Fin 3),
        (if h : u • q₀ = q ∧ u⁻¹ * 1 * u ∈ MulAction.stabilizer (Equiv.Perm (Fin 3)) q₀ then
          W.character ⟨u⁻¹ * 1 * u, h.2⟩ else 0) =
        if u • q₀ = q then W.character 1 else 0 := fun u => by
      have he : u⁻¹ * 1 * u = 1 := by rw [mul_one, inv_mul_cancel]
      by_cases hu : u • q₀ = q
      · rw [dif_pos ⟨hu, he.symm ▸ (MulAction.stabilizer _ q₀).one_mem⟩, if_pos hu]
        exact congrArg W.character (Subtype.ext he)
      · rw [dif_neg (fun h => hu h.1), if_neg hu]
    simp_rw [hsm]
    by_cases hex : ∃ σ : Equiv.Perm (Fin 3), σ • q₀ = q
    · rcases hex with ⟨σ₀, rfl⟩; rw [if_pos ⟨σ₀, rfl⟩]
      have hcard : (∑ u : Equiv.Perm (Fin 3), if u • q₀ = σ₀ • q₀ then W.character 1 else 0) =
          (Fintype.card ↥(MulAction.stabilizer (Equiv.Perm (Fin 3)) q₀) : ℂ) * W.character 1 := by
        have hce : (Fintype.card ↥(MulAction.stabilizer (Equiv.Perm (Fin 3)) q₀) : ℂ) =
            ((Finset.univ.filter fun u : Equiv.Perm (Fin 3) => u • q₀ = σ₀ • q₀).card : ℂ) :=
          congrArg Nat.cast (Finset.card_bij (fun g _ => σ₀ * g.1)
            (fun g _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [mul_smul, g.2]⟩)
            (fun _ _ _ _ h => Subtype.ext (mul_left_cancel h))
            (fun u hu => ⟨⟨σ₀⁻¹ * u, show (σ₀⁻¹ * u) • q₀ = q₀ by
                rw [mul_smul, (Finset.mem_filter.mp hu).2, inv_smul_smul]⟩,
              Finset.mem_univ _, mul_inv_cancel_left σ₀ u⟩))
        rw [hce, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hne : (Fintype.card ↥(MulAction.stabilizer (Equiv.Perm (Fin 3)) q₀) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [hcard, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    · rw [if_neg hex, Finset.sum_eq_zero (fun u _ => if_neg fun hu => hex ⟨u, hu⟩), mul_zero]
  have horb : ∀ (q₀ : Option (Fin 3) × Option (Fin 3)) (x y : Option (Fin 3)),
      (∃ σ : Equiv.Perm (Fin 3), σ • q₀ = (x, y)) ↔
      ((x = none ↔ q₀.1 = none) ∧ (y = none ↔ q₀.2 = none) ∧ (x = y ↔ q₀.1 = q₀.2)) := by
    intro q₀ x y; refine ⟨?_, ?_⟩
    · rintro ⟨σ, h⟩
      have h1 : q₀.1.map σ = x := congrArg Prod.fst h
      have h2 : q₀.2.map σ = y := congrArg Prod.snd h
      subst h1; subst h2
      cases q₀.1 <;> cases q₀.2 <;> simp [Option.map, σ.injective.eq_iff]
    · rcases q₀ with ⟨a, b⟩
      have h1pt : ∀ u v : Fin 3, ∃ σ : Equiv.Perm (Fin 3), σ u = v :=
        fun u v => ⟨Equiv.swap u v, Equiv.swap_apply_left u v⟩
      have h2pt : ∀ u₁ u₂ v₁ v₂ : Fin 3, (v₁ = v₂ ↔ u₁ = u₂) →
          ∃ σ : Equiv.Perm (Fin 3), σ u₁ = v₁ ∧ σ u₂ = v₂ := fun u₁ u₂ v₁ v₂ he => by
        by_cases hu : u₁ = u₂
        · subst hu; rw [← he.mpr rfl]; exact ⟨Equiv.swap u₁ v₁, Equiv.swap_apply_left _ _,
            Equiv.swap_apply_left _ _⟩
        · have hv : v₁ ≠ v₂ := fun h => hu (he.mp h)
          let τ := Equiv.swap u₁ v₁
          have hne : v₁ ≠ τ u₂ := fun h => hu (τ.injective ((Equiv.swap_apply_left u₁ v₁).trans h))
          exact ⟨(Equiv.swap (τ u₂) v₂) * τ,
            by change Equiv.swap (τ u₂) v₂ (τ u₁) = v₁
               have ht1 : τ u₁ = v₁ := Equiv.swap_apply_left u₁ v₁
               rw [ht1, Equiv.swap_apply_of_ne_of_ne hne hv],
            by change Equiv.swap (τ u₂) v₂ (τ u₂) = v₂; exact Equiv.swap_apply_left _ _⟩
      have hps : ∀ (σ : Equiv.Perm (Fin 3)) (p q : Option (Fin 3)),
          σ • (p, q) = (p.map σ, q.map σ) := fun _ _ _ => rfl
      simp_rw [hps]
      cases a with
      | none => cases b with
        | none => cases x <;> cases y <;> simp [Option.map]
        | some u => cases x <;> cases y <;> simp [Option.map, h1pt]
      | some u => cases b with
        | none => cases x <;> cases y <;> simp [Option.map, h1pt]
        | some u₂ =>
          cases x with
          | none => simp [Option.map]
          | some v₁ => cases y with
            | none => simp [Option.map]
            | some v₂ =>
              simp only [reduceCtorEq, Option.some.injEq, true_and, Option.map_some, Prod.mk.injEq]
              exact h2pt u u₂ v₁ v₂
  have hst_cnt : ∀ (q : Option (Fin 3) × Option (Fin 3)) (n : ℕ),
      (sym3List.countP fun σ : Equiv.Perm (Fin 3) => decide (q.1.map σ = q.1 ∧ q.2.map σ = q.2)) =
        n →
      (Fintype.card ↥(MulAction.stabilizer (Equiv.Perm (Fin 3)) q) : ℂ) = (n : ℂ) :=
    fun q n hn => by
      rw [hst, ← hn]; induction sym3List with
      | nil => simp
      | cons σ l ih =>
        have hq : σ • q = q ↔ q.1.map σ = q.1 ∧ q.2.map σ = q.2 := Prod.ext_iff
        simp only [List.map_cons, List.sum_cons, List.countP_cons, ih, hq]
        by_cases h : q.1.map σ = q.1 ∧ q.2.map σ = q.2 <;> simp [h, add_comm]
  have c_nn : (Fintype.card ↥(MulAction.stabilizer (Equiv.Perm (Fin 3))
      ((none : Option (Fin 3)), (none : Option (Fin 3)))) : ℂ) = 6 :=
    (hst_cnt _ 6 (by decide)).trans (by norm_num)
  have c_n0 : (Fintype.card ↥(MulAction.stabilizer (Equiv.Perm (Fin 3))
      ((none : Option (Fin 3)), some (0 : Fin 3))) : ℂ) = 2 :=
    (hst_cnt _ 2 (by decide)).trans (by norm_num)
  have c_0n : (Fintype.card ↥(MulAction.stabilizer (Equiv.Perm (Fin 3))
      (some (0 : Fin 3), (none : Option (Fin 3)))) : ℂ) = 2 :=
    (hst_cnt _ 2 (by decide)).trans (by norm_num)
  have c_00 : (Fintype.card ↥(MulAction.stabilizer (Equiv.Perm (Fin 3))
      (some (0 : Fin 3), some (0 : Fin 3))) : ℂ) = 2 :=
    (hst_cnt _ 2 (by decide)).trans (by norm_num)
  have c_01 : (Fintype.card ↥(MulAction.stabilizer (Equiv.Perm (Fin 3))
      (some (0 : Fin 3), some (1 : Fin 3))) : ℂ) = 1 :=
    (hst_cnt _ 1 (by decide)).trans (by norm_num)
  have hrc1 : ∀ {K : Subgroup (Equiv.Perm (Fin 3))}, (s3StdRep K).character 1 = 2 := by
    intro K; rw [hrc]; norm_num
  have hsc1 : ∀ {K : Subgroup (Equiv.Perm (Fin 3))}, (s3SignRep K).character 1 = 1 := by
    intro K; rw [hsc]; change ((Equiv.Perm.sign (1 : Equiv.Perm (Fin 3)) : ℤ) : ℂ) = 1; simp
  have hsc_conj : ∀ {K : Subgroup (Equiv.Perm (Fin 3))} (u a : Equiv.Perm (Fin 3))
      (h : u⁻¹ * a * u ∈ K),
      (s3SignRep K).character ⟨u⁻¹ * a * u, h⟩ = ((Equiv.Perm.sign a : ℤ) : ℂ) := fun u a h => by
    rw [hsc]; change ((Equiv.Perm.sign (u⁻¹ * a * u) : ℤ) : ℂ) = _
    rw [map_mul, map_mul, map_inv, mul_comm (Equiv.Perm.sign u)⁻¹, mul_assoc,
      inv_mul_cancel, mul_one]
  have hs01 : ((Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) : ℤ) : ℂ) = -1 := by
    rw [Equiv.Perm.sign_swap (by decide)]; norm_num
  have hc3s : ((Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) : ℤ) : ℂ) = 1 := by
    rw [map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]; norm_num
  have _ := hsv; have _ := hms; have _ := hpe; have _ := hsp
  have htr_gen : ∀ (q₀ q : Option (Fin 3) × Option (Fin 3)) (a : Equiv.Perm (Fin 3))
      (W : ComplexRep ↥(MulAction.stabilizer (Equiv.Perm (Fin 3)) q₀)) (c : ℂ),
      (∀ u h, W.character ⟨u⁻¹ * a * u, h⟩ = c) →
      (indBundle q₀ W).fiberTrace a q =
        (Fintype.card ↥(MulAction.stabilizer (Equiv.Perm (Fin 3)) q₀) : ℂ)⁻¹ *
          ((sym3List.map fun u =>
            if u • q₀ = q ∧ (u⁻¹ * a * u) • q₀ = q₀ then (1 : ℂ) else 0).sum * c) :=
    fun q₀ q a W c hc => by
      rw [indBundle_fiberTrace]; congr 1
      have hs : ∀ u : Equiv.Perm (Fin 3),
          (if h : u • q₀ = q ∧ u⁻¹ * a * u ∈ MulAction.stabilizer (Equiv.Perm (Fin 3)) q₀
           then W.character ⟨u⁻¹ * a * u, h.2⟩ else 0) =
          (if u • q₀ = q ∧ (u⁻¹ * a * u) • q₀ = q₀ then (1 : ℂ) else 0) * c := fun u => by
        by_cases h : u • q₀ = q ∧ u⁻¹ * a * u ∈ MulAction.stabilizer (Equiv.Perm (Fin 3)) q₀
        · have h' : u • q₀ = q ∧ (u⁻¹ * a * u) • q₀ = q₀ := h
          rw [dif_pos h, hc u h.2, if_pos h', one_mul]
        · have h' : ¬(u • q₀ = q ∧ (u⁻¹ * a * u) • q₀ = q₀) := h
          rw [dif_neg h, if_neg h', zero_mul]
      simp_rw [hs, ← Finset.sum_mul, sym3_sum]
  have hcnt : ∀ (q₀ q : Option (Fin 3) × Option (Fin 3)) (a : Equiv.Perm (Fin 3)),
      (sym3List.map fun u =>
        if u • q₀ = q ∧ (u⁻¹ * a * u) • q₀ = q₀ then (1 : ℂ) else 0).sum =
      ((sym3List.countP fun u : Equiv.Perm (Fin 3) => decide
        ((q₀.1.map u = q.1 ∧ q₀.2.map u = q.2) ∧
         (q₀.1.map (u⁻¹ * a * u) = q₀.1 ∧ q₀.2.map (u⁻¹ * a * u) = q₀.2)) : ℕ) : ℂ) := by
    intro q₀ q a; induction sym3List with
    | nil => simp
    | cons u us ih =>
      have h1 : u • q₀ = q ↔ q₀.1.map u = q.1 ∧ q₀.2.map u = q.2 := Prod.ext_iff
      have h2 : (u⁻¹ * a * u) • q₀ = q₀ ↔
          q₀.1.map (u⁻¹ * a * u) = q₀.1 ∧ q₀.2.map (u⁻¹ * a * u) = q₀.2 := Prod.ext_iff
      simp only [List.map_cons, List.sum_cons, List.countP_cons, ih, h1, h2]
      by_cases h : (q₀.1.map u = q.1 ∧ q₀.2.map u = q.2) ∧
          (q₀.1.map (u⁻¹ * a * u) = q₀.1 ∧ q₀.2.map (u⁻¹ * a * u) = q₀.2)
      · rw [if_pos h, decide_eq_true h, if_pos rfl, Nat.cast_add, Nat.cast_one, add_comm]
      · rw [if_neg h, decide_eq_false h, if_neg Bool.false_ne_true, add_zero, zero_add]
  have hrc_s01 : ∀ {K : Subgroup (Equiv.Perm (Fin 3))} (u : Equiv.Perm (Fin 3))
      (h : u⁻¹ * Equiv.swap 0 1 * u ∈ K),
      (s3StdRep K).character ⟨u⁻¹ * Equiv.swap 0 1 * u, h⟩ = 0 := fun u h => by
    have es : ∀ v ∈ sym3List, let τ := v⁻¹ * Equiv.swap (0 : Fin 3) 1 * v
        (τ 0 = 0 ∧ τ 1 = 2) ∨ (τ 0 = 2 ∧ τ 1 = 1) ∨ (τ 0 = 1 ∧ τ 1 = 0) := by decide
    rw [hrc]
    rcases es u (sym3_all u) with ⟨a0, b1⟩ | ⟨a0, b1⟩ | ⟨a0, b1⟩ <;> norm_num [a0, b1, Fin.ext_iff]
  have hrc_c3 : ∀ {K : Subgroup (Equiv.Perm (Fin 3))} (u : Equiv.Perm (Fin 3))
      (h : u⁻¹ * (Equiv.swap 0 1 * Equiv.swap 1 2) * u ∈ K),
      (s3StdRep K).character ⟨u⁻¹ * (Equiv.swap 0 1 * Equiv.swap 1 2) * u, h⟩ = -1 := fun u h => by
    have e01 : ∀ v ∈ sym3List,
        let τ := v⁻¹ * (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) * v
        τ 0 ≠ 0 ∧ τ 1 ≠ 1 ∧ ((τ 0 = 2 ∧ τ 1 ≠ 2) ∨ (τ 0 ≠ 2 ∧ τ 1 = 2)) := by decide
    rw [hrc]; rcases e01 u (sym3_all u) with ⟨a0, b1, ⟨a2, b2⟩ | ⟨a2, b2⟩⟩
    · rw [if_neg a0, if_neg b1, if_pos a2, if_neg b2]; norm_num
    · rw [if_neg a0, if_neg b1, if_neg a2, if_pos b2]; norm_num
  have hf01 : ¬((0 : Fin 3) = 1) := by decide
  refine ⟨fun x y => ?_, fun i j => ?_, ?_⟩
  · have step1 : ∀ (q₀ : Option (Fin 3) × Option (Fin 3))
        (W : ComplexRep ↥(MulAction.stabilizer (Equiv.Perm (Fin 3)) q₀)) (v : ℂ),
        W.character 1 = v → (indBundle q₀ W).fiberTrace 1 (x, y) =
          if ((x = none ↔ q₀.1 = none) ∧ (y = none ↔ q₀.2 = none) ∧ (x = y ↔ q₀.1 = q₀.2))
          then v else 0 := fun q₀ W v hv => by rw [hft1, hv, if_congr (horb q₀ x y) rfl rfl]
    have h1v : ∀ (q₀ : Option (Fin 3) × Option (Fin 3)) (v : ℂ) (P : Prop) [Decidable P],
        (((x = none ↔ q₀.1 = none) ∧ (y = none ↔ q₀.2 = none) ∧ (x = y ↔ q₀.1 = q₀.2)) ↔ P) →
        (if ((x = none ↔ q₀.1 = none) ∧ (y = none ↔ q₀.2 = none) ∧ (x = y ↔ q₀.1 = q₀.2))
         then v else 0) = if P then v else 0 := fun _ _ P _ h => by
      by_cases hp : P
      · rw [if_pos (h.mpr hp), if_pos hp]
      · rw [if_neg (fun hq => hp (h.mp hq)), if_neg hp]
    have e_nn : ((x = none ↔ True) ∧ (y = none ↔ True) ∧ (x = y ↔ True)) ↔
        (x = none ∧ y = none) :=
      ⟨fun h => ⟨h.1.mpr trivial, h.2.1.mpr trivial⟩,
       fun ⟨e1, e2⟩ => ⟨iff_of_true e1 trivial, iff_of_true e2 trivial,
         iff_of_true (e1.trans e2.symm) trivial⟩⟩
    have e_ns : ((x = none ↔ True) ∧ (y = none ↔ False) ∧ (x = y ↔ False)) ↔
        (x = none ∧ y ≠ none) :=
      ⟨fun h => ⟨h.1.mpr trivial, h.2.1.mp⟩,
       fun ⟨e1, e2⟩ => ⟨iff_of_true e1 trivial, iff_of_false e2 id,
         iff_of_false (fun e => e2 (e.symm.trans e1)) id⟩⟩
    have e_sn : ((x = none ↔ False) ∧ (y = none ↔ True) ∧ (x = y ↔ False)) ↔
        (x ≠ none ∧ y = none) :=
      ⟨fun h => ⟨h.1.mp, h.2.1.mpr trivial⟩,
       fun ⟨e1, e2⟩ => ⟨iff_of_false e1 id, iff_of_true e2 trivial,
         iff_of_false (fun e => e1 (e.trans e2)) id⟩⟩
    have e_eq : ((x = none ↔ False) ∧ (y = none ↔ False) ∧ (x = y ↔ True)) ↔
        (x ≠ none ∧ x = y) :=
      ⟨fun h => ⟨h.1.mp, h.2.2.mpr trivial⟩,
       fun ⟨e1, e2⟩ => ⟨iff_of_false e1 id, iff_of_false (e2 ▸ e1) id, iff_of_true e2 trivial⟩⟩
    have e_ne : ((x = none ↔ False) ∧ (y = none ↔ False) ∧ (x = y ↔ False)) ↔
        (x ≠ none ∧ y ≠ none ∧ x ≠ y) :=
      ⟨fun h => ⟨h.1.mp, h.2.1.mp, h.2.2.mp⟩,
       fun ⟨e1, e2, e3⟩ => ⟨iff_of_false e1 id, iff_of_false e2 id, iff_of_false e3 id⟩⟩
    have tr_nn : ((none : Option (Fin 3)) = none ↔ True) := iff_of_true rfl trivial
    have tr_sn : (some (0 : Fin 3) = none ↔ False) := iff_of_false (by intro h; cases h) id
    have tr_s1 : (some (1 : Fin 3) = none ↔ False) := iff_of_false (by intro h; cases h) id
    have tr_01 : (some (0 : Fin 3) = some (1 : Fin 3) ↔ False) :=
      iff_of_false (fun h => hf01 (Option.some.inj h)) id
    have tr_ns : ((none : Option (Fin 3)) = some 0 ↔ False) :=
      iff_of_false (by intro h; cases h) id
    have tr_00 : (some (0 : Fin 3) = some (0 : Fin 3) ↔ True) := iff_of_true rfl trivial
    cases b <;> fin_cases k <;> dsimp only [g2IrredBundle]
    · exact (step1 _ _ 1 (htc _)).trans (h1v _ _ _ (by rw [tr_nn]; exact e_nn))
    · exact (step1 _ _ 1 (htc _)).trans (h1v _ _ _ (by rw [tr_nn, tr_sn, tr_ns]; exact e_ns))
    · exact (step1 _ _ 2 hrc1).trans (h1v _ _ _ (by rw [tr_nn]; exact e_nn))
    · exact (step1 _ _ 1 hsc1).trans (h1v _ _ _ (by rw [tr_nn, tr_sn, tr_ns]; exact e_ns))
    · exact (step1 _ _ 1 hsc1).trans (h1v _ _ _ (by rw [tr_nn]; exact e_nn))
    · exact (step1 _ _ 1 (htc _)).trans (h1v _ _ _ (by rw [tr_sn, tr_00]; exact e_eq))
    · exact (step1 _ _ 1 (htc _)).trans (h1v _ _ _ (by rw [tr_sn, tr_nn]; exact e_sn))
    · exact (step1 _ _ 1 (htc _)).trans (h1v _ _ _ (by rw [tr_sn, tr_s1, tr_01]; exact e_ne))
    · exact (step1 _ _ 1 hsc1).trans (h1v _ _ _ (by rw [tr_sn, tr_nn]; exact e_sn))
    · exact (step1 _ _ 1 hsc1).trans (h1v _ _ _ (by rw [tr_sn, tr_00]; exact e_eq))
  · let s01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    have step2 : ∀ (q₀ : Option (Fin 3) × Option (Fin 3))
        (W : ComplexRep ↥(MulAction.stabilizer (Equiv.Perm (Fin 3)) q₀)) (c : ℂ)
        (a d : Fin 2) (n : ℕ),
        (∀ u h, W.character ⟨u⁻¹ * s01 * u, h⟩ = c) →
        (sym3List.countP fun u : Equiv.Perm (Fin 3) => decide
          ((q₀.1.map u = (match a with | 0 => none | 1 => some 2) ∧
            q₀.2.map u = (match d with | 0 => none | 1 => some 2)) ∧
           (q₀.1.map (u⁻¹ * s01 * u) = q₀.1 ∧ q₀.2.map (u⁻¹ * s01 * u) = q₀.2))) = n →
        (indBundle q₀ W).fiberTrace s01
          ((match a with | 0 => none | 1 => some 2), (match d with | 0 => none | 1 => some 2)) =
        (Fintype.card ↥(MulAction.stabilizer (Equiv.Perm (Fin 3)) q₀) : ℂ)⁻¹ *
          ((n : ℂ) * c) :=
      fun q₀ W c a d n hc hn => by rw [htr_gen _ _ _ _ c hc, hcnt, hn]
    have chk2 : ∀ (q₀ : Option (Fin 3) × Option (Fin 3))
        (W : ComplexRep ↥(MulAction.stabilizer (Equiv.Perm (Fin 3)) q₀)) (s c : ℂ)
        (n00 n01 n10 n11 : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ),
        (Fintype.card ↥(MulAction.stabilizer (Equiv.Perm (Fin 3)) q₀) : ℂ) = s →
        (∀ u h, W.character ⟨u⁻¹ * s01 * u, h⟩ = c) →
        (let f (a d : Fin 2) := sym3List.countP fun u : Equiv.Perm (Fin 3) => decide
            ((q₀.1.map u = (match a with | 0 => none | 1 => some 2) ∧
              q₀.2.map u = (match d with | 0 => none | 1 => some 2)) ∧
             (q₀.1.map (u⁻¹ * s01 * u) = q₀.1 ∧ q₀.2.map (u⁻¹ * s01 * u) = q₀.2))
         f 0 0 = n00 ∧ f 0 1 = n01 ∧ f 1 0 = n10 ∧ f 1 1 = n11) →
        (s⁻¹ * ((n00 : ℂ) * c) = M 0 0 ∧ s⁻¹ * ((n01 : ℂ) * c) = M 0 1 ∧
         s⁻¹ * ((n10 : ℂ) * c) = M 1 0 ∧ s⁻¹ * ((n11 : ℂ) * c) = M 1 1) →
        (indBundle q₀ W).fiberTrace (Equiv.swap 0 1)
          ((match i with | 0 => none | 1 => some 2), (match j with | 0 => none | 1 => some 2)) =
        M i j :=
      fun q₀ W s c n00 n01 n10 n11 M hs hc ⟨e00, e01, e10, e11⟩ ⟨v00, v01, v10, v11⟩ => by
      fin_cases i <;> fin_cases j
      exacts [(step2 q₀ W c 0 0 n00 hc e00).trans (hs ▸ v00),
        (step2 q₀ W c 0 1 n01 hc e01).trans (hs ▸ v01),
        (step2 q₀ W c 1 0 n10 hc e10).trans (hs ▸ v10),
        (step2 q₀ W c 1 1 n11 hc e11).trans (hs ▸ v11)]
    have hc1 : ∀ {K : Subgroup (Equiv.Perm (Fin 3))} (u : Equiv.Perm (Fin 3))
        (h : u⁻¹ * Equiv.swap 0 1 * u ∈ K),
        (ComplexRep.trivial ↥K).character ⟨u⁻¹ * Equiv.swap 0 1 * u, h⟩ = 1 := fun _ _ => htc _
    have hcm : ∀ {K : Subgroup (Equiv.Perm (Fin 3))} (u : Equiv.Perm (Fin 3))
        (h : u⁻¹ * Equiv.swap 0 1 * u ∈ K),
        (s3SignRep K).character ⟨u⁻¹ * Equiv.swap 0 1 * u, h⟩ = -1 :=
      fun u h => (hsc_conj u _ h).trans hs01
    cases b <;> fin_cases k <;> dsimp only [g2IrredBundle]
    · exact chk2 _ _ 6 1 6 0 0 0 _ c_nn hc1 (by decide) (by dsimp [midSlice2]; norm_num)
    · exact chk2 _ _ 2 1 0 2 0 0 _ c_n0 hc1 (by decide) (by dsimp [midSlice2]; norm_num)
    · exact chk2 _ _ 6 0 6 0 0 0 _ c_nn hrc_s01 (by decide)
        (by dsimp [midSlice2]; norm_num [Matrix.zero_apply])
    · exact chk2 _ _ 2 (-1) 0 2 0 0 _ c_n0 hcm (by decide) (by dsimp [midSlice2]; norm_num)
    · exact chk2 _ _ 6 (-1) 6 0 0 0 _ c_nn hcm (by decide) (by dsimp [midSlice2]; norm_num)
    · exact chk2 _ _ 2 1 0 0 0 2 _ c_00 hc1 (by decide) (by dsimp [midSlice2]; norm_num)
    · exact chk2 _ _ 2 1 0 0 2 0 _ c_0n hc1 (by decide) (by dsimp [midSlice2]; norm_num)
    · exact chk2 _ _ 1 1 0 0 0 0 _ c_01 hc1 (by decide)
        (by dsimp [midSlice2]; norm_num [Matrix.zero_apply])
    · exact chk2 _ _ 2 (-1) 0 0 2 0 _ c_0n hcm (by decide) (by dsimp [midSlice2]; norm_num)
    · exact chk2 _ _ 2 (-1) 0 0 0 2 _ c_00 hcm (by decide) (by dsimp [midSlice2]; norm_num)
  · let c3 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    have step3 : ∀ (q₀ : Option (Fin 3) × Option (Fin 3))
        (W : ComplexRep ↥(MulAction.stabilizer (Equiv.Perm (Fin 3)) q₀)) (c : ℂ) (n : ℕ),
        (∀ u h, W.character ⟨u⁻¹ * c3 * u, h⟩ = c) →
        (sym3List.countP fun u : Equiv.Perm (Fin 3) => decide
          ((q₀.1.map u = none ∧ q₀.2.map u = none) ∧
           (q₀.1.map (u⁻¹ * c3 * u) = q₀.1 ∧ q₀.2.map (u⁻¹ * c3 * u) = q₀.2))) = n →
        (indBundle q₀ W).fiberTrace c3 (none, none) =
        (Fintype.card ↥(MulAction.stabilizer (Equiv.Perm (Fin 3)) q₀) : ℂ)⁻¹ *
          ((n : ℂ) * c) :=
      fun q₀ W c n hc hn => by rw [htr_gen _ _ _ _ c hc, hcnt, hn]
    have hs3 : ∀ {K : Subgroup (Equiv.Perm (Fin 3))} (u : Equiv.Perm (Fin 3))
        (h : u⁻¹ * c3 * u ∈ K), (s3SignRep K).character ⟨u⁻¹ * c3 * u, h⟩ = 1 :=
      fun u h => (hsc_conj u _ h).trans hc3s
    cases b <;> fin_cases k <;> dsimp only [g2IrredBundle]
    · rw [step3 _ _ 1 6 (fun _ _ => htc _) (by decide), c_nn]; norm_num; rfl
    · rw [step3 _ _ 1 0 (fun _ _ => htc _) (by decide), c_n0]; norm_num; rfl
    · rw [step3 _ _ (-1) 6 (fun u h => hrc_c3 u h) (by decide), c_nn]; norm_num; rfl
    · rw [step3 _ _ 1 0 hs3 (by decide), c_n0]; norm_num; rfl
    · rw [step3 _ _ 1 6 hs3 (by decide), c_nn]; norm_num; rfl
    · rw [step3 _ _ 1 0 (fun _ _ => htc _) (by decide), c_00]; norm_num; rfl
    · rw [step3 _ _ 1 0 (fun _ _ => htc _) (by decide), c_0n]; norm_num; rfl
    · rw [step3 _ _ 1 0 (fun _ _ => htc _) (by decide), c_01]; norm_num; rfl
    · rw [step3 _ _ 1 0 hs3 (by decide), c_0n]; norm_num; rfl
    · rw [step3 _ _ 1 0 hs3 (by decide), c_00]; norm_num; rfl

lemma g2MidMap_mul (f g : AsymptoticHeckeG2) :
    (∑ c, ∑ r, asympMulG2 f g (.mid c r) • KGAlgebra.classOf (g2IrredBundle c r)) =
    (∑ b₁, ∑ k₁, f (.mid b₁ k₁) • KGAlgebra.classOf (g2IrredBundle b₁ k₁)) *
    (∑ b₂, ∑ k₂, g (.mid b₂ k₂) • KGAlgebra.classOf (g2IrredBundle b₂ k₂)) := by
  have hbm : ∀ b₁ k₁ b₂ k₂,
      KGAlgebra.classOf (g2IrredBundle b₁ k₁) * KGAlgebra.classOf (g2IrredBundle b₂ k₂) =
        ∑ c, ∑ r, (gammaG2 (.mid b₁ k₁) (.mid b₂ k₂) (.mid c r) : ℂ) •
          KGAlgebra.classOf (g2IrredBundle c r) := fun b₁ k₁ b₂ k₂ => by
    apply (artinWedderburnHom_bijective (Equiv.Perm (Fin 3)) (Option (Fin 3))).1
    suffices hsl : ∀ a : Equiv.Perm (Fin 3),
        sliceAlgHom (Equiv.Perm (Fin 3)) (Option (Fin 3)) a
          (KGAlgebra.classOf (g2IrredBundle b₁ k₁) * KGAlgebra.classOf (g2IrredBundle b₂ k₂)) =
        sliceAlgHom (Equiv.Perm (Fin 3)) (Option (Fin 3)) a
          (∑ c, ∑ r, (gammaG2 (.mid b₁ k₁) (.mid b₂ k₂) (.mid c r) : ℂ) •
            KGAlgebra.classOf (g2IrredBundle c r)) by
      funext p; refine LinearMap.ext fun φ => Subtype.ext (LinearMap.ext fun x => ?_)
      change (sliceAlgHom _ _ p.1.rep _).1 (φ.1 x) = (sliceAlgHom _ _ p.1.rep _).1 (φ.1 x)
      rw [hsl p.1.rep]
    have hss1 : ∀ (a : Equiv.Perm (Fin 3))
        (gn : (fixedPermRep (Equiv.Perm (Fin 3)) (Option (Fin 3)) a).space) pt,
        (sliceAlgHom (Equiv.Perm (Fin 3)) (Option (Fin 3)) a
          (∑ c, ∑ r, (gammaG2 (.mid b₁ k₁) (.mid b₂ k₂) (.mid c r) : ℂ) •
            KGAlgebra.classOf (g2IrredBundle c r))).1 gn pt =
        ∑ c, ∑ r, (gammaG2 (.mid b₁ k₁) (.mid b₂ k₂) (.mid c r) : ℂ) *
          (sliceAlgHom (Equiv.Perm (Fin 3)) (Option (Fin 3)) a
            (KGAlgebra.classOf (g2IrredBundle c r))).1 gn pt := fun a gn pt => by
      let ev : KGAlgebra (Equiv.Perm (Fin 3)) (Option (Fin 3)) →+ ℂ :=
        { toFun := fun x => (sliceAlgHom _ _ a x).1 gn pt
          map_zero' := by rw [map_zero]; rfl
          map_add' := fun x y => by rw [map_add]; rfl }
      have h1 : (sliceAlgHom _ _ a
          (∑ c, ∑ r, (gammaG2 (.mid b₁ k₁) (.mid b₂ k₂) (.mid c r) : ℂ) •
            KGAlgebra.classOf (g2IrredBundle c r))).1 gn pt =
          ∑ c, ∑ r, ev ((gammaG2 (.mid b₁ k₁) (.mid b₂ k₂) (.mid c r) : ℂ) •
            KGAlgebra.classOf (g2IrredBundle c r)) :=
        (map_sum ev _ _).trans (Finset.sum_congr rfl fun _ _ => map_sum ev _ _)
      rw [h1]; refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ => ?_
      change (sliceAlgHom _ _ a (_ • _)).1 gn pt = _; rw [map_smul]; rfl
    have hmulS : ∀ (a : Equiv.Perm (Fin 3))
        (x y : KGAlgebra (Equiv.Perm (Fin 3)) (Option (Fin 3)))
        (gn : (fixedPermRep (Equiv.Perm (Fin 3)) (Option (Fin 3)) a).space) pt,
        (sliceAlgHom _ _ a (x * y)).1 gn pt =
          (sliceAlgHom _ _ a x).1 (fun z => (sliceAlgHom _ _ a y).1 gn z) pt :=
      fun _ _ _ _ _ => by rw [map_mul]; rfl
    have hcr : ∀ (a₀ u : Equiv.Perm (Fin 3)),
        sliceAlgHom _ _ a₀ (KGAlgebra.classOf (g2IrredBundle b₁ k₁) *
          KGAlgebra.classOf (g2IrredBundle b₂ k₂)) =
        sliceAlgHom _ _ a₀ (∑ c, ∑ r, (gammaG2 (.mid b₁ k₁) (.mid b₂ k₂) (.mid c r) : ℂ) •
          KGAlgebra.classOf (g2IrredBundle c r)) →
        sliceAlgHom _ _ (u * a₀ * u⁻¹) (KGAlgebra.classOf (g2IrredBundle b₁ k₁) *
          KGAlgebra.classOf (g2IrredBundle b₂ k₂)) =
        sliceAlgHom _ _ (u * a₀ * u⁻¹) (∑ c, ∑ r,
          (gammaG2 (.mid b₁ k₁) (.mid b₂ k₂) (.mid c r) : ℂ) •
            KGAlgebra.classOf (g2IrredBundle c r)) := fun a₀ u h0 => by
      have hp : ∀ (V : EquivBundle (Equiv.Perm (Fin 3)) (Option (Fin 3) × Option (Fin 3)))
          (gn : FixedPt (Option (Fin 3)) (u * a₀ * u⁻¹) → ℂ) pt,
          (sliceAlgHom _ _ (u * a₀ * u⁻¹) (KGAlgebra.classOf V)).1 gn pt =
            (sliceAlgHom _ _ a₀ (KGAlgebra.classOf V)).1
              (fun z => gn ⟨u • z.1, by rw [mul_smul, mul_smul, inv_smul_smul, z.2]⟩)
              ⟨u⁻¹ • pt.1, by
                have h := pt.2; rwa [mul_smul, mul_smul, smul_eq_iff_eq_inv_smul] at h⟩ :=
        fun V gn pt => by
          rw [sliceAlgHom_classOf, sliceAlgHom_classOf]
          exact Finset.sum_bij (fun w _ => ⟨u⁻¹ • w.1, by
              have h := w.2; rwa [mul_smul, mul_smul, smul_eq_iff_eq_inv_smul] at h⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Subtype.ext (MulAction.injective u⁻¹ (congrArg Subtype.val h)))
            (fun z _ => ⟨⟨u • z.1, by rw [mul_smul, mul_smul, inv_smul_smul, z.2]⟩,
              Finset.mem_univ _, Subtype.ext (inv_smul_smul u z.1)⟩)
            (fun w _ => by
              congr 1
              · have he : (u⁻¹ • pt.1, u⁻¹ • w.1) = u⁻¹ • (pt.1, w.1) := rfl
                rw [he, fiberTrace_conj, inv_inv]
              · exact congrArg gn (Subtype.ext (smul_inv_smul u w.1).symm))
      apply Subtype.ext; refine LinearMap.ext fun fn => funext fun q => ?_
      have hL : (sliceAlgHom _ _ (u * a₀ * u⁻¹) (KGAlgebra.classOf (g2IrredBundle b₁ k₁) *
          KGAlgebra.classOf (g2IrredBundle b₂ k₂))).1 fn q =
          (sliceAlgHom _ _ a₀ (KGAlgebra.classOf (g2IrredBundle b₁ k₁) *
            KGAlgebra.classOf (g2IrredBundle b₂ k₂))).1
            (fun z => fn ⟨u • z.1, by rw [mul_smul, mul_smul, inv_smul_smul, z.2]⟩)
            ⟨u⁻¹ • q.1, by
              have h := q.2; rwa [mul_smul, mul_smul, smul_eq_iff_eq_inv_smul] at h⟩ := by
        rw [hmulS (u * a₀ * u⁻¹), hp,
          hmulS a₀ _ _ (fun z => fn ⟨u • z.1, by rw [mul_smul, mul_smul, inv_smul_smul, z.2]⟩)]
        refine congrArg (fun h =>
          (sliceAlgHom _ _ a₀ (KGAlgebra.classOf (g2IrredBundle b₁ k₁))).1 h _) (funext fun z => ?_)
        convert hp (g2IrredBundle b₂ k₂) fn ⟨u • z.1, by
          rw [mul_smul, mul_smul, inv_smul_smul, z.2]⟩ using 2
        exact Subtype.ext (inv_smul_smul u z.1).symm
      have heq0 : (sliceAlgHom _ _ a₀ (KGAlgebra.classOf (g2IrredBundle b₁ k₁) *
            KGAlgebra.classOf (g2IrredBundle b₂ k₂))).1
            (fun z => fn ⟨u • z.1, by rw [mul_smul, mul_smul, inv_smul_smul, z.2]⟩)
            ⟨u⁻¹ • q.1, by
              have h := q.2; rwa [mul_smul, mul_smul, smul_eq_iff_eq_inv_smul] at h⟩ =
          (sliceAlgHom _ _ a₀ (∑ c, ∑ r, (gammaG2 (.mid b₁ k₁) (.mid b₂ k₂) (.mid c r) : ℂ) •
            KGAlgebra.classOf (g2IrredBundle c r))).1
            (fun z => fn ⟨u • z.1, by rw [mul_smul, mul_smul, inv_smul_smul, z.2]⟩)
            ⟨u⁻¹ • q.1, by
              have h := q.2; rwa [mul_smul, mul_smul, smul_eq_iff_eq_inv_smul] at h⟩ := by
        rw [h0]
      refine hL.trans (heq0.trans ((hss1 a₀ _ _).trans ((Finset.sum_congr rfl fun c _ =>
        Finset.sum_congr rfl fun r _ => congrArg (_ * ·) (hp _ fn q).symm).trans
          (hss1 (u * a₀ * u⁻¹) fn q).symm)))
    have hmsM : ∀ {n : Type} (c : ℂ) (M : Matrix n n ℂ) x y, (c • M) x y = c * M x y :=
      fun _ _ _ _ => rfl
    have hslc : ∀ (a : Equiv.Perm (Fin 3)) V
        (gn : (fixedPermRep (Equiv.Perm (Fin 3)) (Option (Fin 3)) a).space) pt,
        (sliceAlgHom _ _ a (KGAlgebra.classOf V)).1 gn pt =
          ∑ y : FixedPt (Option (Fin 3)) a, V.fiberTrace a (pt.1, y.1) * gn y :=
      fun a V gn pt => sliceAlgHom_classOf a V gn pt
    have ha1 : sliceAlgHom _ _ (1 : Equiv.Perm (Fin 3))
        (KGAlgebra.classOf (g2IrredBundle b₁ k₁) * KGAlgebra.classOf (g2IrredBundle b₂ k₂)) =
      sliceAlgHom _ _ 1 (∑ c, ∑ r, (gammaG2 (.mid b₁ k₁) (.mid b₂ k₂) (.mid c r) : ℂ) •
        KGAlgebra.classOf (g2IrredBundle c r)) := by
      let eqv : Option (Fin 3) ≃ FixedPt (Option (Fin 3)) (1 : Equiv.Perm (Fin 3)) :=
        ⟨fun x => ⟨x, one_smul _ x⟩, fun q => q.1, fun _ => rfl, fun _ => rfl⟩
      apply Subtype.ext; refine LinearMap.ext fun fn => funext fun q => ?_
      rw [hmulS, hss1, sliceAlgHom_classOf]; simp_rw [hslc, ← Equiv.sum_comp eqv,
        (g2IrredBundle_fiberTrace _ _).1, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hst1 : ∀ z : Option (Fin 3),
          (∑ y, midSlice1 b₁ k₁ q.1 y * (midSlice1 b₂ k₂ y z * fn (eqv z))) =
          ∑ c, ∑ r, (gammaG2 (.mid b₁ k₁) (.mid b₂ k₂) (.mid c r) : ℂ) *
            (midSlice1 c r q.1 z * fn (eqv z)) := fun z => by
        have h1 : (∑ y, midSlice1 b₁ k₁ q.1 y * (midSlice1 b₂ k₂ y z * fn (eqv z))) =
            (midSlice1 b₁ k₁ * midSlice1 b₂ k₂) q.1 z * fn (eqv z) :=
          (Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm).trans (Finset.sum_mul _ _ _).symm
        rw [h1, (midSlice_mul b₁ b₂ k₁ k₂).1, Matrix.sum_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun c _ => by
          rw [Matrix.sum_apply, Finset.sum_mul]
          exact Finset.sum_congr rfl fun r _ => by rw [hmsM, mul_assoc]
      exact (Finset.sum_congr rfl fun z _ => hst1 z).trans
        (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm))
    have ha2 : sliceAlgHom _ _ (Equiv.swap (0 : Fin 3) 1)
        (KGAlgebra.classOf (g2IrredBundle b₁ k₁) * KGAlgebra.classOf (g2IrredBundle b₂ k₂)) =
      sliceAlgHom _ _ (Equiv.swap 0 1) (∑ c, ∑ r,
        (gammaG2 (.mid b₁ k₁) (.mid b₂ k₂) (.mid c r) : ℂ) •
          KGAlgebra.classOf (g2IrredBundle c r)) := by
      let emb : Fin 2 → FixedPt (Option (Fin 3)) (Equiv.swap (0 : Fin 3) 1)
        | 0 => ⟨none, rfl⟩ | 1 => ⟨some 2, rfl⟩
      let invEmb : FixedPt (Option (Fin 3)) (Equiv.swap (0 : Fin 3) 1) → Fin 2 :=
        fun q => match q.1 with | none => 0 | some _ => 1
      let eqv : Fin 2 ≃ FixedPt (Option (Fin 3)) (Equiv.swap (0 : Fin 3) 1) :=
        ⟨emb, invEmb, fun i => by fin_cases i <;> rfl, fun ⟨x, hx⟩ => by
          cases x with
          | none => rfl
          | some u => fin_cases u; exacts [absurd hx (by decide), absurd hx (by decide), rfl]⟩
      have hft : ∀ c r i j, (g2IrredBundle c r).fiberTrace (Equiv.swap 0 1)
          ((eqv i).1, (eqv j).1) = midSlice2 c r i j :=
        fun c r i j => by
          fin_cases i <;> fin_cases j
          exacts [(g2IrredBundle_fiberTrace c r).2.1 0 0, (g2IrredBundle_fiberTrace c r).2.1 0 1,
            (g2IrredBundle_fiberTrace c r).2.1 1 0, (g2IrredBundle_fiberTrace c r).2.1 1 1]
      apply Subtype.ext; refine LinearMap.ext fun fn => funext fun q => ?_
      obtain ⟨i, rfl⟩ := eqv.surjective q
      rw [hmulS, hss1, sliceAlgHom_classOf]; simp_rw [hslc, ← Equiv.sum_comp eqv,
        hft, Finset.mul_sum]
      have hmm : ∀ x z, (∑ y, midSlice2 b₁ k₁ x y * midSlice2 b₂ k₂ y z) =
          (midSlice2 b₁ k₁ * midSlice2 b₂ k₂) x z := fun _ _ => rfl
      rw [Finset.sum_comm]; simp_rw [← mul_assoc, ← Finset.sum_mul, hmm,
        (midSlice_mul b₁ b₂ k₁ k₂).2.1, Matrix.sum_apply, hmsM, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have ha3 : sliceAlgHom _ _ (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)
        (KGAlgebra.classOf (g2IrredBundle b₁ k₁) * KGAlgebra.classOf (g2IrredBundle b₂ k₂)) =
      sliceAlgHom _ _ (Equiv.swap 0 1 * Equiv.swap 1 2) (∑ c, ∑ r,
        (gammaG2 (.mid b₁ k₁) (.mid b₂ k₂) (.mid c r) : ℂ) •
          KGAlgebra.classOf (g2IrredBundle c r)) := by
      have hu : ∀ q : FixedPt (Option (Fin 3)) (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2),
          q = ⟨none, rfl⟩ := fun ⟨x, hx⟩ => by cases x with
        | none => rfl
        | some u => fin_cases u <;> exact absurd hx (by decide)
      have hs1 : ∀ F : FixedPt (Option (Fin 3)) (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) → ℂ,
          (∑ q, F q) = F ⟨none, rfl⟩ := fun F =>
        Finset.sum_eq_single ⟨none, rfl⟩ (fun q _ h => False.elim (h (hu q)))
          (fun h => False.elim (h (Finset.mem_univ _)))
      apply Subtype.ext; refine LinearMap.ext fun fn => funext fun q => ?_
      rw [hu q, hmulS, hss1, sliceAlgHom_classOf, hs1, hslc, hs1,
        (g2IrredBundle_fiberTrace b₁ k₁).2.2, (g2IrredBundle_fiberTrace b₂ k₂).2.2, ← mul_assoc,
        (midSlice_mul b₁ b₂ k₁ k₂).2.2, Finset.sum_mul]
      exact Finset.sum_congr rfl fun c _ => by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ => by
          rw [hslc, hs1, (g2IrredBundle_fiberTrace c r).2.2, mul_assoc]
    intro a; have ha := sym3_all a
    simp only [sym3List, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ha1
    · exact ha2
    · have : Equiv.swap (0 : Fin 3) 2 = Equiv.swap 1 2 * Equiv.swap 0 1 * (Equiv.swap 1 2)⁻¹ :=
        Equiv.ext fun i => by fin_cases i <;> rfl
      rw [this]; exact hcr _ _ ha2
    · have : Equiv.swap (1 : Fin 3) 2 = Equiv.swap 0 2 * Equiv.swap 0 1 * (Equiv.swap 0 2)⁻¹ :=
        Equiv.ext fun i => by fin_cases i <;> rfl
      rw [this]; exact hcr _ _ ha2
    · exact ha3
    · have : Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 =
          Equiv.swap 0 1 * (Equiv.swap 0 1 * Equiv.swap 1 2) * (Equiv.swap 0 1)⁻¹ :=
        Equiv.ext fun i => by fin_cases i <;> rfl
      rw [this]; exact hcr _ _ ha3
  simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, hbm, Finset.smul_sum, smul_smul,
    asympMulG2_mid, Finset.sum_smul]
  exact sum4_reorder _

lemma g2MidMap_one :
    (∑ c, ∑ r, asympOneG2 (.mid c r) • KGAlgebra.classOf (g2IrredBundle c r)) =
      (1 : KGAlgebra (Equiv.Perm (Fin 3)) (Option (Fin 3))) := by
  apply (artinWedderburnHom_bijective (Equiv.Perm (Fin 3)) (Option (Fin 3))).1
  funext p; refine LinearMap.ext fun φ => Subtype.ext (LinearMap.ext fun x => funext fun q => ?_)
  change (sliceAlgHom _ _ p.1.rep _).1 (φ.1 x) q = (sliceAlgHom _ _ p.1.rep 1).1 (φ.1 x) q
  have h1 : (∑ c, ∑ r, asympOneG2 (.mid c r) • KGAlgebra.classOf (g2IrredBundle c r)) =
      KGAlgebra.classOf (g2IrredBundle false 0) + KGAlgebra.classOf (g2IrredBundle true 0) := by
    rw [Fintype.sum_bool]; simp [Fin.sum_univ_five, asympOneG2, add_comm]
  rw [h1, map_one, map_add]
  have hsL := sliceAlgHom_classOf p.1.rep (g2IrredBundle false 0) (φ.1 x) q
  have hsR := sliceAlgHom_classOf p.1.rep (g2IrredBundle true 0) (φ.1 x) q
  refine (congrArg₂ (· + ·) hsL hsR).trans ?_
  rw [← Finset.sum_add_distrib, Finset.sum_eq_single q]
  · rw [← add_mul]
    suffices (g2IrredBundle false 0).fiberTrace p.1.rep (q.1, q.1) +
        (g2IrredBundle true 0).fiberTrace p.1.rep (q.1, q.1) = 1 by rw [this, one_mul]; rfl
    dsimp only [g2IrredBundle]; rw [indBundle_fiberTrace, indBundle_fiberTrace]
    have htc : ∀ {K : Subgroup (Equiv.Perm (Fin 3))} (g : ↥K),
        (ComplexRep.trivial ↥K).character g = 1 := fun _ => by
      change LinearMap.trace ℂ ℂ LinearMap.id = 1
      rw [LinearMap.trace_id, Module.finrank_self, Nat.cast_one]
    simp only [htc]
    let p00 : Option (Fin 3) × Option (Fin 3) := (some 0, some 0)
    let pnn : Option (Fin 3) × Option (Fin 3) := (none, none)
    cases hq : q.1 with
    | none =>
      have h0 : ∀ u : Equiv.Perm (Fin 3), ¬(u • p00 = pnn) := fun _ h => by
        cases (Prod.mk.inj h).1
      have ha : ∀ u : Equiv.Perm (Fin 3),
          u • pnn = pnn ∧ u⁻¹ * p.1.rep * u ∈ MulAction.stabilizer (Equiv.Perm (Fin 3)) pnn :=
        fun _ => ⟨rfl, rfl⟩
      have hd0 : ∀ u : Equiv.Perm (Fin 3),
          (if _ : u • p00 = pnn ∧ u⁻¹ * p.1.rep * u ∈ MulAction.stabilizer _ p00 then (1 : ℂ)
            else 0) = 0 := fun u => dif_neg fun h => h0 u h.1
      have hd1 : ∀ u : Equiv.Perm (Fin 3),
          (if _ : u • pnn = pnn ∧ u⁻¹ * p.1.rep * u ∈ MulAction.stabilizer _ pnn then (1 : ℂ)
            else 0) = 1 := fun u => dif_pos (ha u)
      change _ * (∑ u, if _ : u • pnn = pnn ∧ _ then (1 : ℂ) else 0) +
        _ * (∑ u, if _ : u • p00 = pnn ∧ _ then (1 : ℂ) else 0) = 1
      rw [Finset.sum_congr rfl (fun u _ => hd1 u), Finset.sum_congr rfl (fun u _ => hd0 u),
        Finset.sum_const_zero, mul_zero, add_zero, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one]
      have hc : Fintype.card ↥(MulAction.stabilizer (Equiv.Perm (Fin 3)) pnn) =
          Fintype.card (Equiv.Perm (Fin 3)) :=
        Fintype.card_of_bijective ⟨fun _ _ h => Subtype.ext h, fun σ => ⟨⟨σ, rfl⟩, rfl⟩⟩
      rw [hc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    | some j =>
      have h0 : ∀ u : Equiv.Perm (Fin 3), ¬(u • pnn = (some j, some j)) := fun _ h => by
        cases (Prod.mk.inj h).1
      have hiff : ∀ u : Equiv.Perm (Fin 3),
          (u • p00 = (some j, some j) ∧
            u⁻¹ * p.1.rep * u ∈ MulAction.stabilizer (Equiv.Perm (Fin 3)) p00) ↔
          u 0 = j := fun u =>
        ⟨fun h => Option.some.inj (Prod.mk.inj h.1).1, fun hu =>
          ⟨Prod.ext (congrArg some hu) (congrArg some hu), by
            have hf : p.1.rep j = j := by
              have hq2 : p.1.rep • q.1 = q.1 := q.2
              rw [hq] at hq2; exact Option.some.inj hq2
            have hg : (u⁻¹ * p.1.rep * u) 0 = 0 := by
              change u⁻¹ (p.1.rep (u 0)) = 0; rw [hu, hf, ← hu]; exact u.symm_apply_apply 0
            exact Prod.ext (congrArg some hg) (congrArg some hg)⟩⟩
      have hd0 : ∀ u : Equiv.Perm (Fin 3),
          (if _ : u • pnn = (some j, some j) ∧
            u⁻¹ * p.1.rep * u ∈ MulAction.stabilizer _ pnn then (1 : ℂ) else 0) = 0 :=
        fun u => dif_neg fun h => h0 u h.1
      have hd1 : ∀ u : Equiv.Perm (Fin 3),
          (if _ : u • p00 = (some j, some j) ∧
            u⁻¹ * p.1.rep * u ∈ MulAction.stabilizer _ p00 then (1 : ℂ) else 0) =
          if u 0 = j then 1 else 0 := fun u => by
        by_cases h : u 0 = j
        · rw [dif_pos ((hiff u).mpr h), if_pos h]
        · rw [dif_neg (fun hp => h ((hiff u).mp hp)), if_neg h]
      change _ * (∑ u, if _ : u • pnn = (some j, some j) ∧ _ then (1 : ℂ) else 0) +
        _ * (∑ u, if _ : u • p00 = (some j, some j) ∧ _ then (1 : ℂ) else 0) = 1
      rw [Finset.sum_congr rfl (fun u _ => hd0 u), Finset.sum_congr rfl (fun u _ => hd1 u),
        Finset.sum_const_zero, mul_zero, zero_add, ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcj : (Finset.univ.filter fun u : Equiv.Perm (Fin 3) => u 0 = j).card =
          Fintype.card ↥(MulAction.stabilizer (Equiv.Perm (Fin 3)) p00) := by
        rw [← Finset.card_univ]
        exact Finset.card_bij (fun u hu => ⟨Equiv.swap 0 j * u, by
            have hu0 : u 0 = j := (Finset.mem_filter.mp hu).2
            have hg : (Equiv.swap 0 j * u) 0 = 0 := by
              change Equiv.swap 0 j (u 0) = 0; rw [hu0]; exact Equiv.swap_apply_right 0 j
            exact Prod.ext (congrArg some hg) (congrArg some hg)⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => mul_left_cancel (congrArg Subtype.val h))
          (fun s _ => ⟨Equiv.swap 0 j * s.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hs : s.1 0 = 0 := Option.some.inj (Prod.mk.inj s.2).1
            change Equiv.swap 0 j (s.1 0) = j; rw [hs]; exact Equiv.swap_apply_left 0 j⟩,
            Subtype.ext (by simp)⟩)
      rw [hcj, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  · intro w _ hw
    have hz : ∀ pt : Option (Fin 3), (indBundle (G := Equiv.Perm (Fin 3)) (pt, pt)
        (ComplexRep.trivial _)).fiberTrace p.1.rep (q.1, w.1) = 0 := fun pt => by
      rw [indBundle_fiberTrace]
      have hd : ∀ u : Equiv.Perm (Fin 3),
          (if h : u • (pt, pt) = (q.1, w.1) ∧
            u⁻¹ * p.1.rep * u ∈ MulAction.stabilizer (Equiv.Perm (Fin 3)) (pt, pt) then
            (ComplexRep.trivial ↥(MulAction.stabilizer (Equiv.Perm (Fin 3)) (pt, pt))).character
              ⟨u⁻¹ * p.1.rep * u, h.2⟩ else 0) = 0 := fun u =>
        dif_neg fun h => by
          have h1 : (pt.map u, pt.map u) = (q.1, w.1) := h.1
          exact hw (Subtype.ext ((Prod.mk.inj h1).2.symm.trans (Prod.mk.inj h1).1))
      simp_rw [hd, Finset.sum_const_zero, mul_zero]
    rw [← add_mul]; dsimp only [g2IrredBundle]; rw [hz none, hz (some 0), zero_add, zero_mul]
  · intro h; exact False.elim (h (Finset.mem_univ q))

/-- Middle-cell `ℂ`-algebra projection
`J(W(G_2)) →ₐ[ℂ] ℂ ⊗_ℤ K_{S_3}(X_{G_2} × X_{G_2})` (`X_{G_2} = Option (Fin 3)`). -/
theorem cmah_zero :
    (∑ b : Bool, ∑ k : Fin 5, (0 : AsymptoticHeckeG2) (.mid b k) • KGAlgebra.classOf (g2IrredBundle b k)) = 0 :=
  Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => zero_smul _ _
theorem cmah_add (f g : AsymptoticHeckeG2) :
    (∑ b : Bool, ∑ k : Fin 5, (f + g) (.mid b k) • KGAlgebra.classOf (g2IrredBundle b k)) =
      (∑ b : Bool, ∑ k : Fin 5, f (.mid b k) • KGAlgebra.classOf (g2IrredBundle b k)) +
      (∑ b : Bool, ∑ k : Fin 5, g (.mid b k) • KGAlgebra.classOf (g2IrredBundle b k)) :=
  (Finset.sum_congr rfl fun b _ => (Finset.sum_congr rfl fun k _ => add_smul (f (.mid b k)) (g (.mid b k)) _).trans
    Finset.sum_add_distrib).trans Finset.sum_add_distrib
theorem cmah_comm (c : ℂ) :
    (∑ b : Bool, ∑ k : Fin 5, (algebraMap ℂ AsymptoticHeckeG2 c) (.mid b k) • KGAlgebra.classOf (g2IrredBundle b k)) =
      algebraMap ℂ (KGAlgebra (Equiv.Perm (Fin 3)) (Option (Fin 3))) c :=
  (Finset.sum_congr rfl fun b _ => (Finset.sum_congr rfl fun k _ => mul_smul c (asympOneG2 (.mid b k)) _).trans
    Finset.smul_sum.symm).trans (Finset.smul_sum.symm.trans ((congrArg (c • ·) g2MidMap_one).trans (Algebra.algebraMap_eq_smul_one c).symm))
noncomputable def cellMidAlgHomG2 : @AlgHom ℂ AsymptoticHeckeG2 (KGAlgebra (Equiv.Perm (Fin 3)) (Option (Fin 3))) _ instRingAsympG2.toSemiring (Algebra.TensorProduct.instSemiring (R := ℤ) (A := ℂ) (B := KGRing (Equiv.Perm (Fin 3)) (Option (Fin 3)))) instAlgebraAsympG2 (kgAlgebraComplex (Equiv.Perm (Fin 3)) (Option (Fin 3))) where
  toFun f := @Finset.sum Bool _ (Algebra.TensorProduct.instSemiring (R := ℤ) (A := ℂ) (B := KGRing (Equiv.Perm (Fin 3)) (Option (Fin 3)))).toAddCommMonoid Finset.univ fun b => @Finset.sum (Fin 5) _ (Algebra.TensorProduct.instSemiring (R := ℤ) (A := ℂ) (B := KGRing (Equiv.Perm (Fin 3)) (Option (Fin 3)))).toAddCommMonoid Finset.univ fun k => @HSMul.hSMul ℂ _ _ (@instHSMul ℂ _ (kgAlgebraComplex (Equiv.Perm (Fin 3)) (Option (Fin 3))).toModule.toSMul) (f (.mid b k)) (KGAlgebra.classOf (g2IrredBundle b k)); map_one' := g2MidMap_one; map_mul' := g2MidMap_mul; map_zero' := cmah_zero; map_add' := cmah_add; commutes' := cmah_comm

/-- **Direct Unconditional Basis-Preserving Cell Isomorphism
`J(W(G_2)) ≃ₐ[ℂ] ℂ × (ℂ ⊗_ℤ K_{S_3}(X_{G_2} × X_{G_2})) × ℂ`** (`X_{G_2} = Option (Fin 3)`),
sending the `10` middle-cell asymptotic basis elements `{t_{mid b k}}` bijectively onto Lusztig's
canonical vector-bundle basis `canonicalBasisSet (Equiv.Perm (Fin 3)) (Option (Fin 3))`. -/
private lemma s3Option_kg_finrank :
    Module.finrank ℂ (KGAlgebra (Equiv.Perm (Fin 3)) (Option (Fin 3))) = 10 := by
  let G3 := Equiv.Perm (Fin 3); let Y := Option (Fin 3) × Option (Fin 3)
  change Module.finrank ℂ (ℂ ⊗[ℤ] KGGroup G3 Y) = 10
  rw [Module.finrank_eq_card_basis (kgTensorBasis G3 Y)]
  have hs3 : Fintype.card G3 = 6 := by simpa [sym3List] using sym3_sum (fun _ : G3 => (1 : ℕ))
  have hsum : (∑ a : G3, ∑ q : Y,
      ∑ b : IrredBundleClass G3 Y, b.rep.fiberTrace a q * b.rep.fiberTrace a⁻¹ q) =
      6 * (Fintype.card (IrredBundleClass G3 Y) : ℂ) := by
    have hsw : ∀ a : G3,
        (∑ q : Y, ∑ b : IrredBundleClass G3 Y, b.rep.fiberTrace a q * b.rep.fiberTrace a⁻¹ q) =
        ∑ b : IrredBundleClass G3 Y, ∑ q : Y, b.rep.fiberTrace a q * b.rep.fiberTrace a⁻¹ q :=
      fun _ => Finset.sum_comm
    simp_rw [hsw]; rw [Finset.sum_comm]
    have hb : ∀ b : IrredBundleClass G3 Y,
        (∑ a : G3, ∑ q : Y, b.rep.fiberTrace a q * b.rep.fiberTrace a⁻¹ q) = 6 := fun b => by
      have h1 := finrank_bundleHomSubmodule b.rep b.rep
      have hsc : Module.finrank ℂ ↥(bundleHomSubmodule b.rep b.rep) = 1 := by
        classical
        change Module.finrank ℂ ↥(bundleHomSubmodule b.out.1 b.out.1) = 1
        rw [finrank_bundleHom_irred b.out.2 b.out.2, if_pos ⟨EquivBundleEquiv.refl b.out.1⟩]
      rw [hsc, hs3, Nat.cast_one, Nat.cast_ofNat] at h1
      exact mul_left_cancel₀ (by norm_num : (6 : ℂ)⁻¹ ≠ 0)
        (h1.symm.trans (by norm_num : (1 : ℂ) = 6⁻¹ * 6))
    simp_rw [hb, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  let optL : List (Option (Fin 3)) := [none, some 0, some 1, some 2]
  have hopt : ∀ F : Option (Fin 3) → ℕ, (∑ x, F x) = (optL.map F).sum := fun F => by
    simp only [optL, Fintype.sum_option, Fin.sum_univ_three, List.map, List.sum_cons,
      List.sum_nil, add_zero, add_assoc]
  have h60n : (∑ a : G3, ∑ q : Y,
      if a • q = q then
        (Finset.univ.filter fun z : G3 => z • q = q ∧ z * a * z⁻¹ = a).card else 0) = 60 := by
    have hred : ∀ a : G3,
        (∑ q : Y, if a • q = q then
          (Finset.univ.filter fun z : G3 => z • q = q ∧ z * a * z⁻¹ = a).card else 0) =
        (sym3List.map fun z => if decide (z * a * z⁻¹ = a) = true then
          (optL.map fun x => if decide (x.map a = x ∧ x.map z = x) = true then 1 else 0).sum ^ 2
          else 0).sum := fun a => by
      rw [← sym3_sum]; simp_rw [Finset.card_filter, ← hopt]
      have hc : ∀ q : Y, (if a • q = q then
          ∑ z : G3, if z • q = q ∧ z * a * z⁻¹ = a then 1 else 0 else 0) =
          ∑ z : G3, if decide (z * a * z⁻¹ = a) = true then
            if a • q = q ∧ z • q = q then 1 else 0 else 0 := fun q => by
        by_cases ha : a • q = q
        · rw [if_pos ha]
          exact Finset.sum_congr rfl fun z _ => by by_cases hz : z * a * z⁻¹ = a <;> simp [ha, hz]
        · rw [if_neg ha]
          refine (Finset.sum_eq_zero fun z _ => ?_).symm
          rw [if_neg (fun h : a • q = q ∧ z • q = q => ha h.1), ite_self]
      simp_rw [hc]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : z * a * z⁻¹ = a
      · simp only [hz, decide_true, ↓reduceIte, sq, Finset.sum_mul, Finset.mul_sum]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        change (if (x.map a, y.map a) = (x, y) ∧ (x.map z, y.map z) = (x, y) then 1 else 0) = _
        simp only [decide_eq_true_eq]
        by_cases hx : x.map a = x ∧ x.map z = x
        · by_cases hy : y.map a = y ∧ y.map z = y
          · rw [if_pos ⟨Prod.ext hx.1 hy.1, Prod.ext hx.2 hy.2⟩, if_pos hx, if_pos hy, mul_one]
          · have hnp : ¬((x.map a, y.map a) = (x, y) ∧ (x.map z, y.map z) = (x, y)) :=
              fun h => hy ⟨(Prod.mk.inj h.1).2, (Prod.mk.inj h.2).2⟩
            rw [if_neg hnp, if_pos hx, if_neg hy, zero_mul]
        · have hnp : ¬((x.map a, y.map a) = (x, y) ∧ (x.map z, y.map z) = (x, y)) :=
            fun h => hx ⟨(Prod.mk.inj h.1).1, (Prod.mk.inj h.2).1⟩
          rw [if_neg hnp, if_neg hx, mul_zero]
      · simp [hz]
    simp_rw [hred]; rw [sym3_sum]
    let g (a : G3) : ℕ := (sym3List.map fun z => if decide (z * a * z⁻¹ = a) = true then
      (optL.map fun x => if decide (x.map a = x ∧ x.map z = x) = true then 1 else 0).sum ^ 2
      else 0).sum
    change (sym3List.map g).sum = 60
    have g0 : g 1 = 30 := by decide
    have g1 : g (Equiv.swap 0 1) = 8 := by decide
    have g2 : g (Equiv.swap 0 2) = 8 := by decide
    have g3 : g (Equiv.swap 1 2) = 8 := by decide
    have g4 : g (Equiv.swap 0 1 * Equiv.swap 1 2) = 3 := by decide
    have g5 : g (Equiv.swap 1 2 * Equiv.swap 0 1) = 3 := by decide
    simp only [sym3List, List.map, List.sum_cons, List.sum_nil, g0, g1, g2, g3, g4, g5]; norm_num
  have h60 : (∑ a : G3, ∑ q : Y,
      ∑ b : IrredBundleClass G3 Y, b.rep.fiberTrace a q * b.rep.fiberTrace a⁻¹ q) = 60 := by
    have hn : ((60 : ℕ) : ℂ) = 60 := by norm_num
    rw [← hn, ← h60n, Nat.cast_sum]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun q _ => ?_
    rw [sum_irredBundle_fiberTrace a a q q]
    by_cases h : a • q = q
    · rw [if_pos ⟨h, h⟩, if_pos h]
      exact congrArg Nat.cast
        (congrArg Finset.card (Finset.ext fun _ => by simp only [Finset.mem_filter]))
    · rw [if_neg (fun hp => h hp.1), if_neg h, Nat.cast_zero]
  have h6c : (60 : ℂ) = 6 * (Fintype.card (IrredBundleClass G3 Y) : ℂ) := h60.symm.trans hsum
  have h10 : (Fintype.card (IrredBundleClass G3 Y) : ℂ) = ((10 : ℕ) : ℂ) :=
    mul_left_cancel₀ (by norm_num : (6 : ℂ) ≠ 0) (by rw [Nat.cast_ofNat]; linear_combination -h6c)
  exact Nat.cast_inj.mp h10

/-- **Direct Based `ℂ`-Algebra Equivalence `J(W(G_2)) ≃ₐ[ℂ] ℂ × (ℂ ⊗_ℤ K_{S_3}(X_{G_2}²)) × ℂ`.**
Maps the `10` middle-cell basis elements `t_{mid b k}` onto distinct classes `[g2IrredBundle b k]`
of irreducible `S_3`-equivariant vector bundles on `X_{G_2} × X_{G_2}` (`X_{G_2} = Option (Fin 3)`),
with zero invocation of Bezrukavnikov-Finkelberg-Ostrik. -/
theorem asymptoticHeckeG2_equiv_KGAlgebra :
    Function.Bijective (fun a : AsymptoticHeckeG2 =>
      (cellZeroAlgHomG2 a, cellMidAlgHomG2 a, cellTopAlgHomG2 a)) ∧
    (∀ (b : Bool) (k : Fin 5),
      cellMidAlgHomG2 (tBasisG2 (.mid b k)) ∈
        canonicalBasisSet (Equiv.Perm (Fin 3)) (Option (Fin 3))) ∧
    cellMidAlgHomG2 '' {tBasisG2 (.mid b k) | (b : Bool) (k : Fin 5)} =
      canonicalBasisSet (Equiv.Perm (Fin 3)) (Option (Fin 3)) ∧
    cellMidAlgHomG2 (tBasisG2 .one) = 0 ∧
    cellMidAlgHomG2 (tBasisG2 .w0) = 0 := by
  have hmt : ∀ b k, cellMidAlgHomG2 (tBasisG2 (.mid b k)) =
      KGAlgebra.classOf (g2IrredBundle b k) := fun b k => by
    change (∑ c, ∑ r, tBasisG2 (.mid b k) (.mid c r) •
      KGAlgebra.classOf (g2IrredBundle c r)) = _
    rw [Finset.sum_eq_single b (fun c _ hc => Finset.sum_eq_zero fun _ _ => by
        rw [tBasisG2, if_neg (fun e => hc (WeylG2.mid.inj e).1), zero_smul])
        (fun h => False.elim (h (Finset.mem_univ b))),
      Finset.sum_eq_single k (fun r _ hr => by
        rw [tBasisG2, if_neg (fun e => hr (WeylG2.mid.inj e).2), zero_smul])
        (fun h => False.elim (h (Finset.mem_univ k)))]
    simp [tBasisG2]
  have hinj : Function.Injective (fun a : AsymptoticHeckeG2 =>
      (cellZeroAlgHomG2 a, cellMidAlgHomG2 a, cellTopAlgHomG2 a)) := fun a₁ a₂ h => by
    have hm : cellMidAlgHomG2 (a₁ - a₂) = 0 := by
      rw [map_sub, (Prod.mk.inj (Prod.mk.inj h).2).1, sub_self]
    let α (b : Bool) (k : Fin 5) : ℂ := (a₁ - a₂) (.mid b k)
    have hslice0 : ∀ (a : Equiv.Perm (Fin 3))
        (fn : FixedPt (Option (Fin 3)) a → ℂ) (pt : FixedPt (Option (Fin 3)) a),
        (∑ c : Bool, ∑ r : Fin 5, α c r *
          (sliceAlgHom (Equiv.Perm (Fin 3)) (Option (Fin 3)) a
            (KGAlgebra.classOf (g2IrredBundle c r))).1 fn pt) = 0 := fun a fn pt => by
      let ev : ↥(centralizerEndSubalgebra
          (fixedPermRep (Equiv.Perm (Fin 3)) (Option (Fin 3)) a)) →ₗ[ℂ] ℂ :=
        { toFun := fun T => T.1 fn pt, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have h0 : ev (sliceAlgHom (Equiv.Perm (Fin 3)) (Option (Fin 3)) a
          (cellMidAlgHomG2 (a₁ - a₂))) = 0 := by rw [hm, map_zero, map_zero]
      have hcm : cellMidAlgHomG2 (a₁ - a₂) =
          ∑ c, ∑ r, α c r • KGAlgebra.classOf (g2IrredBundle c r) := rfl
      let φ : KGAlgebra (Equiv.Perm (Fin 3)) (Option (Fin 3)) →ₗ[ℂ] ℂ :=
        ev.comp (sliceAlgHom (Equiv.Perm (Fin 3)) (Option (Fin 3)) a).toLinearMap
      change φ (cellMidAlgHomG2 (a₁ - a₂)) = 0 at h0
      rw [hcm, map_sum] at h0; simp only [map_sum, map_smul, smul_eq_mul] at h0
      exact h0
    have hms : ∀ {n : Type} (c : ℂ) (M : Matrix n n ℂ) u v, (c • M) u v = c * M u v :=
      fun _ _ _ _ => rfl
    have hα : α = 0 := midSlice_inj
      (Matrix.ext fun x y => by
        have hpt := hslice0 1 (fun w => if w.1 = y then 1 else 0) ⟨x, one_smul _ x⟩
        have hev : ∀ c r, (sliceAlgHom _ _ 1 (KGAlgebra.classOf (g2IrredBundle c r))).1
            (fun w : FixedPt (Option (Fin 3)) (1 : Equiv.Perm (Fin 3)) =>
              if w.1 = y then 1 else 0) ⟨x, one_smul _ x⟩ = midSlice1 c r x y := fun c r => by
          rw [sliceAlgHom_classOf, Finset.sum_eq_single ⟨y, one_smul _ y⟩]
          · simp [(g2IrredBundle_fiberTrace c r).1]
          · intro w _ hw; rw [if_neg (fun e => hw (Subtype.ext e)), mul_zero]
          · intro hn; exact False.elim (hn (Finset.mem_univ _))
        simpa only [hev, Matrix.sum_apply, hms, Matrix.zero_apply] using hpt)
      (Matrix.ext fun i j => by
        let emb : Fin 2 → FixedPt (Option (Fin 3)) (Equiv.swap (0 : Fin 3) 1)
          | 0 => ⟨none, rfl⟩ | 1 => ⟨some 2, rfl⟩
        have hemb : ∀ t : Fin 2, (emb t).1 = match t with | 0 => none | 1 => some 2 :=
          fun t => by fin_cases t <;> rfl
        have hpt := hslice0 (Equiv.swap 0 1) (fun w => if w = emb j then 1 else 0) (emb i)
        have hev : ∀ c r, (sliceAlgHom _ _ (Equiv.swap 0 1)
            (KGAlgebra.classOf (g2IrredBundle c r))).1
            (fun w => if w = emb j then 1 else 0) (emb i) = midSlice2 c r i j := fun c r => by
          rw [sliceAlgHom_classOf, Finset.sum_eq_single (emb j)]
          · rw [if_pos rfl, mul_one, hemb i, hemb j]; exact (g2IrredBundle_fiberTrace c r).2.1 i j
          · intro w _ hw; rw [if_neg hw, mul_zero]
          · intro hn; exact False.elim (hn (Finset.mem_univ _))
        simpa only [hev, Matrix.sum_apply, hms, Matrix.zero_apply] using hpt)
      (by
        have hpt := hslice0 (Equiv.swap 0 1 * Equiv.swap 1 2) (fun _ => 1) ⟨none, rfl⟩
        have hev : ∀ c r, (sliceAlgHom _ _ (Equiv.swap 0 1 * Equiv.swap 1 2)
            (KGAlgebra.classOf (g2IrredBundle c r))).1 (fun _ => 1) ⟨none, rfl⟩ =
            midSlice3 c r := fun c r => by
          rw [sliceAlgHom_classOf, Finset.sum_eq_single ⟨none, rfl⟩]
          · rw [mul_one]; exact (g2IrredBundle_fiberTrace c r).2.2
          · intro ⟨x, hx⟩ _ hn; exfalso; apply hn; cases x with
            | none => rfl
            | some u => fin_cases u <;> exact absurd hx (by decide)
          · intro hn; exact False.elim (hn (Finset.mem_univ _))
        simpa only [hev] using hpt)
    funext w; cases w with
    | one => exact (Prod.mk.inj h).1 | w0 => exact (Prod.mk.inj (Prod.mk.inj h).2).2
    | mid b k => exact sub_eq_zero.mp (congrFun (congrFun hα b) k)
  have h10_inj : Function.Injective (fun p : Bool × Fin 5 =>
      cellMidAlgHomG2 (tBasisG2 (.mid p.1 p.2))) := fun p₁ p₂ h => by
    have hv := congrFun (@hinj (tBasisG2 (.mid p₁.1 p₁.2)) (tBasisG2 (.mid p₂.1 p₂.2))
      (Prod.ext rfl (Prod.ext h rfl))) (.mid p₁.1 p₁.2)
    by_cases he : WeylG2.mid p₁.1 p₁.2 = .mid p₂.1 p₂.2
    · exact Prod.ext (WeylG2.mid.inj he).1 (WeylG2.mid.inj he).2
    · simp [tBasisG2, he] at hv
  have hdim_kg := s3Option_kg_finrank
  let combL : AsymptoticHeckeG2 →ₗ[ℂ]
      ℂ × KGAlgebra (Equiv.Perm (Fin 3)) (Option (Fin 3)) × ℂ :=
    { toFun := fun a => (cellZeroAlgHomG2 a, cellMidAlgHomG2 a, cellTopAlgHomG2 a)
      map_add' := fun a b => Prod.ext rfl (Prod.ext (map_add _ a b) rfl)
      map_smul' := fun c a => Prod.ext rfl (Prod.ext (map_smul _ c a) rfl) }
  have hbij : Function.Bijective combL := by
    refine ⟨hinj, ?_⟩
    rw [← LinearMap.range_eq_top]
    have hrk := LinearMap.finrank_range_add_finrank_ker combL
    have hL : Module.finrank ℂ AsymptoticHeckeG2 = 12 := by
      change Module.finrank ℂ (WeylG2 → ℂ) = 12
      rw [Module.finrank_pi, weylG2_coxeter_relations.1]
    have hR : Module.finrank ℂ (ℂ × KGAlgebra (Equiv.Perm (Fin 3)) (Option (Fin 3)) × ℂ) = 12 := by
      rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, hdim_kg]
    rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, hL, ← hR] at hrk
    exact Submodule.eq_top_of_finrank_eq hrk
  have hcb : ∀ b k, cellMidAlgHomG2 (tBasisG2 (.mid b k)) ∈
      canonicalBasisSet (Equiv.Perm (Fin 3)) (Option (Fin 3)) := fun b k => by
    rw [hmt]; exact ⟨g2IrredBundle b k, g2IrredBundle_isIrred b k, rfl⟩
  refine ⟨hbij, hcb, ?_,
    by change (∑ b, ∑ k, tBasisG2 .one (.mid b k) • KGAlgebra.classOf (g2IrredBundle b k)) = 0
       simp [tBasisG2],
    by change (∑ b, ∑ k, tBasisG2 .w0 (.mid b k) • KGAlgebra.classOf (g2IrredBundle b k)) = 0
       simp [tBasisG2]⟩
  let bKG := kgTensorBasis (Equiv.Perm (Fin 3)) (Option (Fin 3) × Option (Fin 3))
  have hcb_eq : canonicalBasisSet (Equiv.Perm (Fin 3)) (Option (Fin 3)) = Set.range bKG := by
    ext t; refine ⟨?_, fun ⟨q, hq⟩ => by subst hq; rw [kgTensorBasis_apply]; exact
      ⟨q.rep, (Quotient.out q).2, rfl⟩⟩
    rintro ⟨V, hV, rfl⟩; let q : IrredBundleClass _ _ := Quotient.mk _ ⟨V, hV⟩
    refine ⟨q, ?_⟩; rw [kgTensorBasis_apply]
    rcases Quotient.exact (Quotient.out_eq q) with ⟨e⟩
    exact congrArg ((1 : ℂ) ⊗ₜ[ℤ] ·) (kgGroup_classOf_equiv e)
  let pick (p : Bool × Fin 5) :=
    (Classical.indefiniteDescription _ ((Set.ext_iff.mp hcb_eq _).mp (hcb p.1 p.2))).1
  have hpick : ∀ p, bKG (pick p) = cellMidAlgHomG2 (tBasisG2 (.mid p.1 p.2)) := fun p =>
    (Classical.indefiniteDescription _ ((Set.ext_iff.mp hcb_eq _).mp (hcb p.1 p.2))).2
  have hpsurj : Function.Surjective pick :=
    ((Fintype.bijective_iff_injective_and_card pick).mpr
      ⟨fun p₁ p₂ h => h10_inj ((hpick p₁).symm.trans ((congrArg bKG h).trans (hpick p₂))), by
        have hfr : Module.finrank ℂ (KGAlgebra (Equiv.Perm (Fin 3)) (Option (Fin 3))) =
            Fintype.card (IrredBundleClass (Equiv.Perm (Fin 3))
              (Option (Fin 3) × Option (Fin 3))) := Module.finrank_eq_card_basis bKG
        rw [hdim_kg] at hfr; rw [← hfr]; decide⟩).2
  ext t; refine ⟨fun ⟨_, ⟨b, k, h1⟩, h2⟩ => by subst h1 h2; exact hcb b k, fun ht => ?_⟩
  rw [hcb_eq] at ht; rcases ht with ⟨q, rfl⟩; rcases hpsurj q with ⟨⟨b, k⟩, rfl⟩
  exact ⟨tBasisG2 (.mid b k), ⟨b, k, rfl⟩, (hpick (b, k)).symm⟩

/-- Lusztig's `ψ(s_b) ∈ J(W(G_2))` (`b = false` for `s₁`, `b = true` for `s₂`). -/
noncomputable def psiGenG2 (b : Bool) : AsymptoticHeckeG2 :=
  -tBasisG2 .one + tBasisG2 (.mid b 0) - tBasisG2 (.mid (!b) 0) +
    tBasisG2 (.mid b 1) + tBasisG2 .w0

noncomputable def psiAltG2 : Bool → ℕ → AsymptoticHeckeG2
  | _, 0 => 1
  | b, n + 1 => psiGenG2 b * psiAltG2 (!b) n

/-- Lusztig's canonical map `ψ : W(G_2) → J(W(G_2))` (J. Algebra 109 (1987), Section 3.1). -/
noncomputable def lusztigPsiOnGroupG2 : WeylG2 → AsymptoticHeckeG2
  | .one => 1
  | .mid b k => psiAltG2 b (k.1 + 1)
  | .w0 => psiAltG2 false 6

private def psiIntG2 (a b : WeylG2) : ℤ :=
  match a with
  | .one => match b with
    | .one => 1 | .mid false 0 => 1 | .mid true 0 => 1 | .w0 => 1 | _ => 0
  | .mid false 0 => match b with
    | .one => -1 | .mid false 0 => 1 | .mid false 1 => 1 | .mid true 0 => -1 | .w0 => 1 | _ => 0
  | .mid false 1 => match b with
    | .one => 1 | .mid false 1 => 1 | .mid false 2 => 1 | .mid true 0 => -1 | .mid true 1 => -1
    | .w0 => 1 | _ => 0
  | .mid false 2 => match b with
    | .one => -1 | .mid false 2 => 1 | .mid false 3 => 1 | .mid true 1 => -1 | .mid true 2 => -1
    | .w0 => 1 | _ => 0
  | .mid false 3 => match b with
    | .one => 1 | .mid false 3 => 1 | .mid false 4 => 1 | .mid true 2 => -1 | .mid true 3 => -1
    | .w0 => 1 | _ => 0
  | .mid false 4 => match b with
    | .one => -1 | .mid false 4 => 1 | .mid true 3 => -1 | .mid true 4 => -1 | .w0 => 1 | _ => 0
  | .mid true 0 => match b with
    | .one => -1 | .mid false 0 => -1 | .mid true 0 => 1 | .mid true 1 => 1 | .w0 => 1 | _ => 0
  | .mid true 1 => match b with
    | .one => 1 | .mid false 0 => -1 | .mid false 1 => -1 | .mid true 1 => 1 | .mid true 2 => 1
    | .w0 => 1 | _ => 0
  | .mid true 2 => match b with
    | .one => -1 | .mid false 1 => -1 | .mid false 2 => -1 | .mid true 2 => 1 | .mid true 3 => 1
    | .w0 => 1 | _ => 0
  | .mid true 3 => match b with
    | .one => 1 | .mid false 2 => -1 | .mid false 3 => -1 | .mid true 3 => 1 | .mid true 4 => 1
    | .w0 => 1 | _ => 0
  | .mid true 4 => match b with
    | .one => -1 | .mid false 3 => -1 | .mid false 4 => -1 | .mid true 4 => 1 | .w0 => 1 | _ => 0
  | .w0 => match b with
    | .one => 1 | .mid false 4 => -1 | .mid true 4 => -1 | .w0 => 1 | _ => 0

private def invPsi12G2 (a b : WeylG2) : ℤ :=
  match a with
  | .one => match b with
    | .one => 1 | .mid false 0 => -1 | .mid false 1 => 1 | .mid false 2 => -1
    | .mid false 3 => 1 | .mid false 4 => -1 | .mid true 0 => -1 | .mid true 1 => 1
    | .mid true 2 => -1 | .mid true 3 => 1 | .mid true 4 => -1 | .w0 => 1 | _ => 0
  | .mid false 0 => match b with
    | .one => 5 | .mid false 0 => 5 | .mid false 1 => -5 | .mid false 2 => 3
    | .mid false 3 => -3 | .mid false 4 => 1 | .mid true 0 => -5 | .mid true 1 => 3
    | .mid true 2 => -3 | .mid true 3 => 1 | .mid true 4 => -1 | .w0 => -1 | _ => 0
  | .mid false 1 => match b with
    | .mid false 1 => 8 | .mid false 2 => -8 | .mid false 3 => 4 | .mid false 4 => -4
    | .mid true 0 => 8 | .mid true 1 => -8 | .mid true 2 => 4 | .mid true 3 => -4 | _ => 0
  | .mid false 2 => match b with
    | .one => 3 | .mid false 0 => 3 | .mid false 1 => -3 | .mid false 2 => 9
    | .mid false 3 => -9 | .mid false 4 => 3 | .mid true 0 => -3 | .mid true 1 => 9
    | .mid true 2 => -9 | .mid true 3 => 3 | .mid true 4 => -3 | .w0 => -3 | _ => 0
  | .mid false 3 => match b with
    | .mid false 1 => 4 | .mid false 2 => -4 | .mid false 3 => 8 | .mid false 4 => -8
    | .mid true 0 => 4 | .mid true 1 => -4 | .mid true 2 => 8 | .mid true 3 => -8 | _ => 0
  | .mid false 4 => match b with
    | .one => 1 | .mid false 0 => 1 | .mid false 1 => -1 | .mid false 2 => 3
    | .mid false 3 => -3 | .mid false 4 => 5 | .mid true 0 => -1 | .mid true 1 => 3
    | .mid true 2 => -3 | .mid true 3 => 5 | .mid true 4 => -5 | .w0 => -5 | _ => 0
  | .mid true 0 => match b with
    | .one => 5 | .mid false 0 => -5 | .mid false 1 => 3 | .mid false 2 => -3
    | .mid false 3 => 1 | .mid false 4 => -1 | .mid true 0 => 5 | .mid true 1 => -5
    | .mid true 2 => 3 | .mid true 3 => -3 | .mid true 4 => 1 | .w0 => -1 | _ => 0
  | .mid true 1 => match b with
    | .mid false 0 => 8 | .mid false 1 => -8 | .mid false 2 => 4 | .mid false 3 => -4
    | .mid true 1 => 8 | .mid true 2 => -8 | .mid true 3 => 4 | .mid true 4 => -4 | _ => 0
  | .mid true 2 => match b with
    | .one => 3 | .mid false 0 => -3 | .mid false 1 => 9 | .mid false 2 => -9
    | .mid false 3 => 3 | .mid false 4 => -3 | .mid true 0 => 3 | .mid true 1 => -3
    | .mid true 2 => 9 | .mid true 3 => -9 | .mid true 4 => 3 | .w0 => -3 | _ => 0
  | .mid true 3 => match b with
    | .mid false 0 => 4 | .mid false 1 => -4 | .mid false 2 => 8 | .mid false 3 => -8
    | .mid true 1 => 4 | .mid true 2 => -4 | .mid true 3 => 8 | .mid true 4 => -8 | _ => 0
  | .mid true 4 => match b with
    | .one => 1 | .mid false 0 => -1 | .mid false 1 => 3 | .mid false 2 => -3
    | .mid false 3 => 5 | .mid false 4 => -5 | .mid true 0 => 1 | .mid true 1 => -1
    | .mid true 2 => 3 | .mid true 3 => -3 | .mid true 4 => 5 | .w0 => -5 | _ => 0
  | .w0 => match b with
    | .one => 1 | .mid false 0 => 1 | .mid false 1 => 1 | .mid false 2 => 1 | .mid false 3 => 1
    | .mid false 4 => 1 | .mid true 0 => 1 | .mid true 1 => 1 | .mid true 2 => 1
    | .mid true 3 => 1 | .mid true 4 => 1 | .w0 => 1 | _ => 0

private def weylG2List : List WeylG2 :=
  [.one, .mid false 0, .mid false 1, .mid false 2, .mid false 3, .mid false 4,
   .mid true 0, .mid true 1, .mid true 2, .mid true 3, .mid true 4, .w0]

private lemma weylG2_sum_list {M : Type*} [AddCommMonoid M] (F : WeylG2 → M) :
    (∑ x : WeylG2, F x) = (weylG2List.map F).sum := by
  have hnd : weylG2List.Nodup := by decide
  have hu : (Finset.univ : Finset WeylG2) = weylG2List.toFinset := by
    ext x; simp only [Finset.mem_univ, List.mem_toFinset, true_iff]
    cases x with
    | one => decide | w0 => decide
    | mid b k => cases b <;> fin_cases k <;> decide
  rw [hu, List.sum_toFinset _ hnd]

private lemma asympInt_mul (p q r : WeylG2 → ℤ)
    (h : ∀ z ∈ weylG2List, (weylG2List.map fun x =>
        (weylG2List.map fun y => p x * q y * (gammaG2 x y z : ℤ)).sum).sum = r z) :
    asympMulG2 (fun w => (p w : ℂ)) (fun w => (q w : ℂ)) = fun w => (r w : ℂ) :=
  funext fun z => by
    have hz : z ∈ weylG2List := by
      cases z with
      | one => decide | w0 => decide
      | mid b k => cases b <;> fin_cases k <;> decide
    have hsum : (∑ x : WeylG2, ∑ y : WeylG2, p x * q y * (gammaG2 x y z : ℤ)) = r z := by
      rw [weylG2_sum_list]; simp_rw [weylG2_sum_list]; exact h z hz
    change (∑ x, ∑ y, (p x : ℂ) * (q y : ℂ) * (gammaG2 x y z : ℂ)) = (r z : ℂ)
    rw [← hsum, Int.cast_sum]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [Int.cast_sum]; refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Int.cast_mul, Int.cast_natCast]

private lemma lusztigPsiOnGroupG2_eq_int (u : WeylG2) :
    lusztigPsiOnGroupG2 u = fun z => (psiIntG2 u z : ℂ) := by
  have hg : ∀ b, psiGenG2 b = fun z => (psiIntG2 (.mid b 0) z : ℂ) := fun b => funext fun z => by
    cases b <;> (cases z with
      | one => simp [psiGenG2, asymp_add_apply, asymp_sub_apply, asymp_neg_apply,
          tBasisG2, psiIntG2]
      | w0 => simp [psiGenG2, asymp_add_apply, asymp_sub_apply, asymp_neg_apply,
          tBasisG2, psiIntG2]
      | mid c r => cases c <;> fin_cases r <;>
          simp [psiGenG2, asymp_add_apply, asymp_sub_apply, asymp_neg_apply,
            tBasisG2, psiIntG2])
  have h1 : (1 : AsymptoticHeckeG2) = fun z => (psiIntG2 .one z : ℂ) := funext fun z => by
    change asympOneG2 z = _; cases z with
      | one => simp [asympOneG2, psiIntG2] | w0 => simp [asympOneG2, psiIntG2]
      | mid c r => cases c <;> fin_cases r <;> simp [asympOneG2, psiIntG2]
  have ha1 : ∀ b, psiAltG2 b 1 = fun z => (psiIntG2 (.mid b 0) z : ℂ) := fun b => by
    change psiGenG2 b * 1 = _; rw [mul_one, hg]
  have ha2 : ∀ b, psiAltG2 b 2 = fun z => (psiIntG2 (.mid b 1) z : ℂ) := fun b => by
    change psiGenG2 b * psiAltG2 (!b) 1 = _; rw [hg, ha1]
    exact asympInt_mul _ _ _ (by cases b <;> decide)
  have ha3 : ∀ b, psiAltG2 b 3 = fun z => (psiIntG2 (.mid b 2) z : ℂ) := fun b => by
    change psiGenG2 b * psiAltG2 (!b) 2 = _; rw [hg, ha2]
    exact asympInt_mul _ _ _ (by cases b <;> decide)
  have ha4 : ∀ b, psiAltG2 b 4 = fun z => (psiIntG2 (.mid b 3) z : ℂ) := fun b => by
    change psiGenG2 b * psiAltG2 (!b) 3 = _; rw [hg, ha3]
    exact asympInt_mul _ _ _ (by cases b <;> decide)
  have ha5 : ∀ b, psiAltG2 b 5 = fun z => (psiIntG2 (.mid b 4) z : ℂ) := fun b => by
    change psiGenG2 b * psiAltG2 (!b) 4 = _; rw [hg, ha4]
    exact asympInt_mul _ _ _ (by cases b <;> decide)
  have ha6 : psiAltG2 false 6 = fun z => (psiIntG2 .w0 z : ℂ) := by
    change psiGenG2 false * psiAltG2 true 5 = _; rw [hg, ha5]; exact asympInt_mul _ _ _ (by decide)
  cases u with
  | one => exact h1 | w0 => exact ha6
  | mid b k => fin_cases k; exacts [ha1 b, ha2 b, ha3 b, ha4 b, ha5 b]

private lemma lusztigPsiOnGroupG2_mul (u v : WeylG2) :
    lusztigPsiOnGroupG2 (u * v) = lusztigPsiOnGroupG2 u * lusztigPsiOnGroupG2 v := by
  have hsq : ∀ b, psiGenG2 b * psiGenG2 b = 1 := fun b => by
    have hg : psiGenG2 b = lusztigPsiOnGroupG2 (.mid b 0) := (mul_one _).symm
    rw [hg, lusztigPsiOnGroupG2_eq_int, show (1 : AsymptoticHeckeG2) =
      lusztigPsiOnGroupG2 .one from rfl, lusztigPsiOnGroupG2_eq_int]
    exact asympInt_mul _ _ _ (by cases b <;> decide)
  have hbr : psiAltG2 false 6 = psiAltG2 true 6 := by
    change psiAltG2 false 6 = psiGenG2 true * psiAltG2 false 5
    have h6 : psiAltG2 false 6 = lusztigPsiOnGroupG2 .w0 := rfl
    have hg : psiGenG2 true = lusztigPsiOnGroupG2 (.mid true 0) := (mul_one _).symm
    have h5 : psiAltG2 false 5 = lusztigPsiOnGroupG2 (.mid false 4) := rfl
    rw [h6, hg, h5, lusztigPsiOnGroupG2_eq_int, lusztigPsiOnGroupG2_eq_int,
      lusztigPsiOnGroupG2_eq_int]
    exact (asympInt_mul _ _ _ (by decide)).symm
  have hs : ∀ (b : Bool) (w : WeylG2),
      lusztigPsiOnGroupG2 (sGenG2 b * w) = psiGenG2 b * lusztigPsiOnGroupG2 w := fun b w => by
    have hcan : ∀ x, x = psiGenG2 b * (psiGenG2 b * x) := fun x => by
      rw [← mul_assoc, hsq, one_mul]
    have hse : ∀ (x y : WeylG2), sGenG2 b * x = y →
        lusztigPsiOnGroupG2 (sGenG2 b * x) = lusztigPsiOnGroupG2 y := fun _ _ h => congrArg _ h
    cases w with
    | one => rw [hse _ (.mid b 0) (by cases b <;> rfl)]; rfl
    | w0 =>
      rw [hse _ (.mid (!b) 4) (by cases b <;> rfl)]
      have hw : lusztigPsiOnGroupG2 .w0 = psiAltG2 b 6 := by cases b; exacts [rfl, hbr]
      rw [hw]; exact hcan _
    | mid c k =>
      by_cases hc : c = b
      · subst c; fin_cases k
        · rw [hse _ .one (by cases b <;> rfl)]
          exact (hcan 1).trans rfl
        · rw [hse _ (.mid (!b) 0) (by cases b <;> rfl)]; exact hcan _
        · rw [hse _ (.mid (!b) 1) (by cases b <;> rfl)]; exact hcan _
        · rw [hse _ (.mid (!b) 2) (by cases b <;> rfl)]; exact hcan _
        · rw [hse _ (.mid (!b) 3) (by cases b <;> rfl)]; exact hcan _
      · have hnb : c = !b := by cases b <;> cases c <;> first | exact False.elim (hc rfl) | rfl
        subst hnb; fin_cases k
        · rw [hse _ (.mid b 1) (by cases b <;> rfl)]; rfl
        · rw [hse _ (.mid b 2) (by cases b <;> rfl)]; rfl
        · rw [hse _ (.mid b 3) (by cases b <;> rfl)]; rfl
        · rw [hse _ (.mid b 4) (by cases b <;> rfl)]; rfl
        · rw [hse _ .w0 (by cases b <;> rfl)]; cases b; exacts [rfl, hbr]
  let altW (b : Bool) (n : ℕ) : WeylG2 :=
    Nat.rec (motive := fun _ => Bool → WeylG2) (fun _ => 1)
      (fun _ ih c => sGenG2 c * ih (!c)) n b
  have halt : ∀ (n : ℕ) (b : Bool),
      lusztigPsiOnGroupG2 (altW b n * v) = psiAltG2 b n * lusztigPsiOnGroupG2 v := by
    intro n; induction n with
    | zero =>
      intro _; change lusztigPsiOnGroupG2 (1 * v) = 1 * lusztigPsiOnGroupG2 v
      rw [one_mul, one_mul]
    | succ n ih =>
      intro b
      change lusztigPsiOnGroupG2 (sGenG2 b * altW (!b) n * v) =
        psiGenG2 b * psiAltG2 (!b) n * lusztigPsiOnGroupG2 v
      rw [mul_assoc (sGenG2 b), hs, ih (!b), mul_assoc]
  cases u with
  | one => exact (congrArg (fun x => lusztigPsiOnGroupG2 (x * v)) rfl).trans (halt 0 false)
  | w0 =>
    have hw : WeylG2.w0 = altW false 6 := rfl
    exact (congrArg (fun x => lusztigPsiOnGroupG2 (x * v)) hw).trans (halt 6 false)
  | mid b k =>
    have hm : WeylG2.mid b k = altW b (k.1 + 1) := by cases b <;> fin_cases k <;> rfl
    exact (congrArg (fun x => lusztigPsiOnGroupG2 (x * v)) hm).trans
      ((halt (k.1 + 1) b).trans (congrArg (· * lusztigPsiOnGroupG2 v)
        (by cases b <;> fin_cases k <;> rfl)))

/-- The complex group algebra `ℂ[W(G_2)]` with group-ring convolution. -/
def GroupAlgebraG2 : Type := WeylG2 → ℂ

noncomputable instance instAddCommGroupGroupAlgG2 : AddCommGroup GroupAlgebraG2 :=
  inferInstanceAs (AddCommGroup (WeylG2 → ℂ))
noncomputable instance instModuleComplexGroupAlgG2 : Module ℂ GroupAlgebraG2 :=
  inferInstanceAs (Module ℂ (WeylG2 → ℂ))
instance instFiniteGroupAlgG2 : Module.Finite ℂ GroupAlgebraG2 :=
  inferInstanceAs (Module.Finite ℂ (WeylG2 → ℂ))

noncomputable def grpMulG2 (f g : GroupAlgebraG2) : GroupAlgebraG2 :=
  fun w => ∑ u : WeylG2, f u * g (u⁻¹ * w)
def grpOneG2 : GroupAlgebraG2 := fun w => if w = 1 then 1 else 0

lemma grpMulG2_assoc (f g h : GroupAlgebraG2) :
    grpMulG2 (grpMulG2 f g) h = grpMulG2 f (grpMulG2 g h) := funext fun w => by
  unfold grpMulG2; simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ =>
    (Equiv.sum_comp (Equiv.mulLeft u)
      (fun v => f u * (g (u⁻¹ * v) * h (v⁻¹ * w)))).symm.trans
      (Finset.sum_congr rfl fun v _ => ?_)
  change f u * (g (u⁻¹ * (u * v)) * h ((u * v)⁻¹ * w)) = f u * (g v * h (v⁻¹ * (u⁻¹ * w)))
  rw [inv_mul_cancel_left, mul_inv_rev, mul_assoc]

lemma grpMulG2_one_l (f : GroupAlgebraG2) : grpMulG2 grpOneG2 f = f :=
  funext fun _ => by unfold grpMulG2 grpOneG2; simp

lemma grpMulG2_one_r (f : GroupAlgebraG2) : grpMulG2 f grpOneG2 = f := funext fun w => by
  unfold grpMulG2 grpOneG2
  have : ∀ u : WeylG2, u⁻¹ * w = 1 ↔ u = w := fun u =>
    ⟨fun h => by simpa [← mul_assoc] using (congrArg (u * ·) h).symm,
     fun h => h ▸ inv_mul_cancel u⟩
  rw [Finset.sum_eq_single w]
  · rw [if_pos ((this w).mpr rfl), mul_one]
  · intro u _ hu; rw [if_neg (fun h => hu ((this u).mp h)), mul_zero]
  · intro hn; exact False.elim (hn (Finset.mem_univ w))

lemma grpMulG2_add_l (f₁ f₂ g : GroupAlgebraG2) :
    grpMulG2 (f₁ + f₂) g = grpMulG2 f₁ g + grpMulG2 f₂ g := funext fun w => by
  change (∑ u, (f₁ u + f₂ u) * g (u⁻¹ * w)) = (∑ u, _) + ∑ u, _
  simp_rw [add_mul, Finset.sum_add_distrib]

lemma grpMulG2_add_r (f g₁ g₂ : GroupAlgebraG2) :
    grpMulG2 f (g₁ + g₂) = grpMulG2 f g₁ + grpMulG2 f g₂ := funext fun w => by
  change (∑ u, f u * (g₁ (u⁻¹ * w) + g₂ (u⁻¹ * w))) = (∑ u, _) + ∑ u, _
  simp_rw [mul_add, Finset.sum_add_distrib]

lemma grpMulG2_zero_l (g : GroupAlgebraG2) : grpMulG2 0 g = 0 :=
  funext fun _ => Finset.sum_eq_zero fun _ _ => zero_mul _
lemma grpMulG2_zero_r (f : GroupAlgebraG2) : grpMulG2 f 0 = 0 :=
  funext fun _ => Finset.sum_eq_zero fun _ _ => mul_zero _

noncomputable instance instRingGroupAlgG2 : Ring GroupAlgebraG2 :=
  { instAddCommGroupGroupAlgG2 with
    mul := grpMulG2, one := grpOneG2, mul_assoc := grpMulG2_assoc,
    one_mul := grpMulG2_one_l, mul_one := grpMulG2_one_r, left_distrib := grpMulG2_add_r,
    right_distrib := grpMulG2_add_l, zero_mul := grpMulG2_zero_l, mul_zero := grpMulG2_zero_r }

lemma grpAlgG2_smul_l (c : ℂ) (f g : GroupAlgebraG2) :
    c • grpMulG2 f g = grpMulG2 (c • f) g := funext fun w => by
  change c * ∑ u, _ = ∑ u, (c * f u) * _; simp_rw [Finset.mul_sum, mul_assoc]

lemma grpAlgG2_smul_r (c : ℂ) (f g : GroupAlgebraG2) :
    c • grpMulG2 f g = grpMulG2 f (c • g) := funext fun w => by
  change c * ∑ u, _ = ∑ u, f u * (c * _); rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

noncomputable instance instAlgebraGroupAlgG2 : Algebra ℂ GroupAlgebraG2 :=
  Algebra.ofModule (fun c a b => (grpAlgG2_smul_l c a b).symm)
    (fun c a b => (grpAlgG2_smul_r c a b).symm)

/-- Group basis element `[w] ∈ ℂ[W(G_2)]`. -/
def ofWeylG2 (w : WeylG2) : GroupAlgebraG2 := fun u => if u = w then 1 else 0

lemma lusztigPsiG2_mul (f g : GroupAlgebraG2) :
    (∑ w, grpMulG2 f g w • lusztigPsiOnGroupG2 w) =
      (∑ u, f u • lusztigPsiOnGroupG2 u) * (∑ v, g v • lusztigPsiOnGroupG2 v) := by
  unfold grpMulG2; simp_rw [Finset.sum_smul, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ =>
    (Equiv.sum_comp (Equiv.mulLeft u)
      (fun v => (f u * g (u⁻¹ * v)) • lusztigPsiOnGroupG2 v)).symm.trans
      (Finset.sum_congr rfl fun v _ => by
        simp [lusztigPsiOnGroupG2_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul,
          mul_comm])

lemma lusztigPsiG2_one :
    (∑ w, grpOneG2 w • lusztigPsiOnGroupG2 w) = (1 : AsymptoticHeckeG2) := by
  unfold grpOneG2; simp [lusztigPsiOnGroupG2, psiAltG2]

lemma lusztigPsiG2_comm (c : ℂ) :
    (∑ w, (algebraMap ℂ GroupAlgebraG2 c) w • lusztigPsiOnGroupG2 w) =
      algebraMap ℂ AsymptoticHeckeG2 c := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  change (∑ w, (c * grpOneG2 w) • lusztigPsiOnGroupG2 w) = c • 1
  simp_rw [mul_smul, ← Finset.smul_sum, lusztigPsiG2_one]

/-- Lusztig's canonical unital `ℂ`-algebra homomorphism `ψ : ℂ[W(G_2)] →ₐ[ℂ] J(W(G_2))`
(J. Algebra 109 (1987), Section 3.1; arXiv:2510.21499v2, Section 7.2). -/
noncomputable def lusztigPsiG2 : GroupAlgebraG2 →ₐ[ℂ] AsymptoticHeckeG2 where
  toFun f := ∑ w : WeylG2, f w • lusztigPsiOnGroupG2 w
  map_one' := lusztigPsiG2_one
  map_mul' := lusztigPsiG2_mul
  map_zero' := Finset.sum_eq_zero fun _ _ => zero_smul _ _
  map_add' f g :=
    (Finset.sum_congr rfl fun w _ => add_smul (f w) (g w) _).trans Finset.sum_add_distrib
  commutes' := lusztigPsiG2_comm

/-- Exact derivation of `lusztigPsiG2` from the `v = 1` specialization of Lusztig's asymptotic map
`ϕ(T̃_{s_i}) = ∑_{d ∈ 𝒟, a(z) = a(d)} h_{T̃_{s_i}, d, z} t_z` (`T̃_{s_i} = c_{s_i} - v⁻¹`). -/
theorem lusztigPsiG2_spec :
    (∀ u : WeylG2, lusztigPsiG2 (ofWeylG2 u) = lusztigPsiOnGroupG2 u) ∧
    (∀ u v : WeylG2, ofWeylG2 (u * v) = ofWeylG2 u * ofWeylG2 v) ∧
    (∀ b : Bool, ∀ hs : WeylG2 → WeylG2 → LaurentZ,
      (∀ d, klBasisG2 (sGenG2 b) * klBasisG2 d = ∑ z, hs d z • klBasisG2 z) →
      lusztigPsiG2 (ofWeylG2 (sGenG2 b)) =
        ∑ z, ((∑ d ∈ ({.one, sGenG2 false, sGenG2 true, .w0} : Finset WeylG2),
          if aFnG2 z = aFnG2 d then evalOneLaurent (hs d z) - (if z = d then 1 else 0)
          else 0 : ℤ) : ℂ) • tBasisG2 z) := by
  have hof : ∀ u, lusztigPsiG2 (ofWeylG2 u) = lusztigPsiOnGroupG2 u := fun u => by
    change (∑ w, (if w = u then (1 : ℂ) else 0) • _) = _; simp
  refine ⟨hof, fun u v => funext fun w => ?_, fun b hs hhs => ?_⟩
  · change (if w = u * v then (1 : ℂ) else 0) =
      ∑ x, (if x = u then 1 else 0) * (if x⁻¹ * w = v then 1 else 0)
    rw [Finset.sum_eq_single u]
    · have : u⁻¹ * w = v ↔ w = u * v :=
        ⟨fun h => by rw [← h, ← mul_assoc, mul_inv_cancel, one_mul],
         fun h => by rw [h, ← mul_assoc, inv_mul_cancel, one_mul]⟩
      rw [if_pos rfl, one_mul]; by_cases h : w = u * v <;> simp [this, h]
    · intro x _ hx; rw [if_neg hx, zero_mul]
    · intro hn; exact False.elim (hn (Finset.mem_univ u))
  · rw [hof]
    have hpg : lusztigPsiOnGroupG2 (sGenG2 b) = psiGenG2 b := by cases b <;> exact mul_one _
    rw [hpg]
    have hu : ∀ (d : WeylG2) (f : WeylG2 → LaurentZ),
        klBasisG2 (sGenG2 b) * klBasisG2 d = ∑ z, f z • klBasisG2 z → hs d = f :=
      fun d _ hf => (heckeG2_kl_aFn_and_gamma.1 (sGenG2 b) d).unique (hhs d) hf
    have h1 := hu .one (fun z => if z = sGenG2 b then 1 else 0)
      (by rw [klBasisG2_sGen_mul]; simp)
    have h2 := hu (sGenG2 b) (fun z => if z = sGenG2 b then vPow 1 + vPow (-1) else 0)
      (by cases b
          · exact (klBasisG2_sGen_mul false (.mid false 0)).trans
              (by rw [Finset.sum_eq_single (sGenG2 false)] <;> simp_all [sGenG2])
          · exact (klBasisG2_sGen_mul true (.mid true 0)).trans
              (by rw [Finset.sum_eq_single (sGenG2 true)] <;> simp_all [sGenG2]))
    have h3 := hu (sGenG2 (!b)) (fun z => if z = .mid b 1 then 1 else 0)
      (by cases b <;> (rw [show sGenG2 (!_) = .mid _ 0 from rfl, klBasisG2_sGen_mul]; simp))
    have h4 := hu .w0 (fun z => if z = .w0 then vPow 1 + vPow (-1) else 0)
      (by simp [klBasisG2_sGen_mul])
    have he1 : evalOneLaurent 1 = 1 := Finsupp.sum_single_index rfl
    have he0 : evalOneLaurent 0 = 0 := Finsupp.sum_zero_index
    have heq : evalOneLaurent (vPow 1 + vPow (-1)) = 2 := by
      unfold evalOneLaurent vPow
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]; norm_num
    funext z
    have hrhs : ∀ c : WeylG2 → ℂ, (∑ w : WeylG2, c w • tBasisG2 w) z = c z := fun c => by
      change (∑ w : WeylG2, c w * if z = w then 1 else 0) = c z; simp
    rw [hrhs]
    cases b
    · rw [Finset.sum_insert (by simp [sGenG2]), Finset.sum_insert (by simp [sGenG2]),
        Finset.sum_insert (by simp [sGenG2]), Finset.sum_singleton]
      have h3' : hs (sGenG2 true) = fun z => if z = .mid false 1 then 1 else 0 := h3
      rw [h1, h2, h3', h4]
      cases z with
      | one => simp [psiGenG2, asymp_add_apply, asymp_sub_apply, asymp_neg_apply,
          tBasisG2_val, sGenG2, aFnG2, he0]
      | w0 => simp [psiGenG2, asymp_add_apply, asymp_neg_apply,
          tBasisG2_val, sGenG2, aFnG2, heq, sub_eq_add_neg]
      | mid c r => cases c <;> fin_cases r <;>
          simp [psiGenG2, asymp_add_apply, asymp_sub_apply, asymp_neg_apply,
            tBasisG2_val, sGenG2, aFnG2, he1, heq, he0]
    · have hset : ({.one, sGenG2 false, sGenG2 true, .w0} : Finset WeylG2) =
          {.one, sGenG2 true, sGenG2 false, .w0} := by ext u; simp [or_left_comm]
      rw [hset, Finset.sum_insert (by simp [sGenG2]), Finset.sum_insert (by simp [sGenG2]),
        Finset.sum_insert (by simp [sGenG2]), Finset.sum_singleton]
      have h3' : hs (sGenG2 false) = fun z => if z = .mid true 1 then 1 else 0 := h3
      rw [h1, h2, h3', h4]
      cases z with
      | one => simp [psiGenG2, asymp_add_apply, asymp_sub_apply, asymp_neg_apply,
          tBasisG2_val, sGenG2, aFnG2, he0]
      | w0 => simp [psiGenG2, asymp_add_apply, asymp_neg_apply,
          tBasisG2_val, sGenG2, aFnG2, heq, sub_eq_add_neg]
      | mid c r => cases c <;> fin_cases r <;>
          simp [psiGenG2, asymp_add_apply, asymp_sub_apply, asymp_neg_apply,
            tBasisG2_val, sGenG2, aFnG2, he1, heq, he0]

/-- Sign-cell new `J(W(G_2))`-module `E_{c_0} = ε` (`a = 0`, dim `1`). -/
abbrev NewRepG2_c0 : Type := PullbackModule cellZeroAlgHomG2 ℂ
/-- Trivial-cell new `J(W(G_2))`-module `E_{c_6} = 1` (`a = 6`, dim `1`). -/
abbrev NewRepG2_c6 : Type := PullbackModule cellTopAlgHomG2 ℂ
/-- Middle-cell new `J(W(G_2))`-module `E_{H, H'}` (`a = 1`, `H ⊴ H' ≤ S_3`). -/
abbrev NewRepG2_mid (H H' : Subgroup (Equiv.Perm (Fin 3))) (hpair : IsNormalPair H H') : Type 1 :=
  PullbackModule cellMidAlgHomG2
    (LusztigNewModule (Equiv.Perm (Fin 3)) (Option (Fin 3)) H H' hpair)

/-- **Unconditional Integral (`ℤ_{≥ 0}`) and Real (`ℝ_{≥ 0}`) Positivity of All New Representations
of `W(G_2)` on the Raw Asymptotic Hecke Algebra `(J(W(G_2)), {t_w})` (G. Lusztig,
arXiv:2510.21499v1 Conjecture 0.3 / v2 Sections 7.2 and 7.5(c), Exceptional Type `G_2`).**
All six new representations of `W(G_2)` — `E_{c_0} = ε` (dim `1`), `E_{c_6} = 1` (dim `1`), and
the four middle-cell modules `E_{1, S_3}` (dim `2`, special), `E_{1, H_{21}}` (dim `3`, strictly
interpolating), `E_{H_{21}, H_{21}}` (dim `5`, constructible), and `E_{S_3, S_3}` (dim `5`,
constructible), and indeed `NewRepG2_mid H H'` for every normal pair `H ⊴ H' ≤ S_3` — are both
`IsIntegrallyPositiveModule` and `IsPositiveModule` over `(J(W(G_2)), {t_w})`.
-/
theorem weylG2_all_newReps_integrallyPositive :
    IsIntegrallyPositiveModule AsymptoticHeckeG2 asymptoticBasisSetG2 NewRepG2_c0 ∧
    IsPositiveModule AsymptoticHeckeG2 asymptoticBasisSetG2 NewRepG2_c0 ∧
    IsIntegrallyPositiveModule AsymptoticHeckeG2 asymptoticBasisSetG2 NewRepG2_c6 ∧
    IsPositiveModule AsymptoticHeckeG2 asymptoticBasisSetG2 NewRepG2_c6 ∧
    (∀ (H H' : Subgroup (Equiv.Perm (Fin 3))) (hpair : IsNormalPair H H'),
      IsIntegrallyPositiveModule AsymptoticHeckeG2 asymptoticBasisSetG2
        (NewRepG2_mid H H' hpair) ∧
      IsPositiveModule AsymptoticHeckeG2 asymptoticBasisSetG2 (NewRepG2_mid H H' hpair)) ∧
    Module.finrank ℂ (NewRepG2_mid ⊥ ⊤ (isNormalPair_bot ⊤)) = 2 ∧
    Module.finrank ℂ (NewRepG2_mid ⊥ s3H21 (isNormalPair_bot s3H21)) = 3 ∧
    Module.finrank ℂ (NewRepG2_mid s3H21 s3H21 (isNormalPair_self s3H21)) = 5 ∧
    Module.finrank ℂ (NewRepG2_mid ⊤ ⊤ (isNormalPair_self ⊤)) = 5 := by
  have h1d : ∀ (φ : AsymptoticHeckeG2 →ₐ[ℂ] ℂ),
      (∀ w, ∃ n : ℕ, φ (tBasisG2 w) = (n : ℂ)) →
      IsIntegrallyPositiveModule AsymptoticHeckeG2 asymptoticBasisSetG2 (PullbackModule φ ℂ) :=
    fun φ hφ => by
      let b1 : Module.Basis (Fin 1) ℂ (PullbackModule φ ℂ) := Module.Basis.singleton (Fin 1) ℂ
      refine ⟨1, b1, fun _ ⟨w, hw⟩ i j => ?_⟩
      subst hw; rcases hφ w with ⟨n, hn⟩; fin_cases i; fin_cases j
      refine ⟨n, ?_⟩
      have hact : tBasisG2 w • b1 0 = φ (tBasisG2 w) • b1 0 := rfl
      change (b1.repr (tBasisG2 w • b1 0)) 0 = (n : ℂ)
      rw [hact, map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
        Finsupp.single_eq_same, hn]
  have hc0 := h1d cellZeroAlgHomG2 fun w => if h : w = .one then
    ⟨1, by subst h; change tBasisG2 .one .one = (1 : ℕ); simp [tBasisG2]⟩
    else ⟨0, by change tBasisG2 w .one = (0 : ℕ); simp [tBasisG2, Ne.symm h]⟩
  have hc6 := h1d cellTopAlgHomG2 fun w => if h : w = .w0 then
    ⟨1, by subst h; change tBasisG2 .w0 .w0 = (1 : ℕ); simp [tBasisG2]⟩
    else ⟨0, by change tBasisG2 w .w0 = (0 : ℕ); simp [tBasisG2, Ne.symm h]⟩
  have hmp : ∀ (H H' : Subgroup (Equiv.Perm (Fin 3))) (hpair : IsNormalPair H H'),
      IsIntegrallyPositiveModule AsymptoticHeckeG2 asymptoticBasisSetG2
        (NewRepG2_mid H H' hpair) := fun H H' hpair => by
    rcases lusztigNewModule_integrallyPositive (Equiv.Perm (Fin 3)) (Option (Fin 3)) H H' hpair
      with ⟨n, b, hb⟩
    refine ⟨n, b, fun _ ⟨w, hw⟩ i j => ?_⟩; subst hw
    rcases asymptoticHeckeG2_equiv_KGAlgebra with ⟨_, hcb, _, hz1, hzw⟩
    cases w with
    | one => refine ⟨0, ?_⟩
             change (b.repr (cellMidAlgHomG2 (tBasisG2 .one) • b j)) i = (0 : ℕ)
             rw [hz1, zero_smul, map_zero, Finsupp.zero_apply, Nat.cast_zero]
    | w0 => refine ⟨0, ?_⟩
            change (b.repr (cellMidAlgHomG2 (tBasisG2 .w0) • b j)) i = (0 : ℕ)
            rw [hzw, zero_smul, map_zero, Finsupp.zero_apply, Nat.cast_zero]
    | mid c r => exact hb _ (hcb c r) i j
  have hpe : ∀ σ τ : Equiv.Perm (Fin 3), σ = τ ↔ σ 0 = τ 0 ∧ σ 1 = τ 1 ∧ σ 2 = τ 2 :=
    fun σ τ => ⟨fun h => by simp [h], fun ⟨e0, e1, e2⟩ => Equiv.ext fun i => by
      fin_cases i <;> assumption⟩
  have hdc : ∀ (H H' : Subgroup (Equiv.Perm (Fin 3))) [DecidablePred (· ∈ H)]
      [DecidablePred (· ∈ H')] (hpair : IsNormalPair H H') (m : ℕ),
      (sym3List.map fun g => if g ∈ H' then 1 else 0).sum * m =
        (sym3List.map fun a => (sym3List.map fun z =>
          if a ∈ H ∧ z ∈ H' ∧ a * z = z * a then
            1 + (if a 0 = 0 ∧ z 0 = 0 then 1 else 0) + (if a 1 = 1 ∧ z 1 = 1 then 1 else 0) +
              (if a 2 = 2 ∧ z 2 = 2 then 1 else 0) else 0).sum).sum →
      0 < (sym3List.map fun g => if g ∈ H' then 1 else 0).sum →
      Module.finrank ℂ (NewRepG2_mid H H' hpair) = m := fun H H' _ _ hpair m he hp => by
    classical
    have hcf := card_mul_finrank_lusztigNewModule (Equiv.Perm (Fin 3)) (Option (Fin 3)) H H' hpair
    have hcH : Fintype.card ↥H' = (sym3List.map fun g => if g ∈ H' then 1 else 0).sum := by
      rw [← sym3_sum, ← Finset.card_filter]
      exact Finset.card_bij (fun g _ => g.1)
        (fun g _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.2⟩) (fun _ _ _ _ h => Subtype.ext h)
        (fun g hg => ⟨⟨g, (Finset.mem_filter.mp hg).2⟩, Finset.mem_univ _, rfl⟩)
    have hr : (Finset.univ.filter fun t :
        (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) × Option (Fin 3) =>
        t.1.1 ∈ H ∧ t.1.2 ∈ H' ∧ t.1.1 * t.1.2 = t.1.2 * t.1.1 ∧
          t.1.1 • t.2 = t.2 ∧ t.1.2 • t.2 = t.2).card =
        (sym3List.map fun g => if g ∈ H' then 1 else 0).sum * m := by
      rw [he, Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type, sym3_sum]
      congr 1; refine List.map_congr_left fun a _ => ?_; rw [sym3_sum]
      congr 1; refine List.map_congr_left fun z _ => ?_
      rw [Fintype.sum_option, Fin.sum_univ_three]
      by_cases h : a ∈ H ∧ z ∈ H' ∧ a * z = z * a
      · have hno : a • (none : Option (Fin 3)) = none ∧ z • (none : Option (Fin 3)) = none :=
          ⟨rfl, rfl⟩
        have hso : ∀ i : Fin 3,
            (a • (some i : Option (Fin 3)) = some i ∧ z • (some i : Option (Fin 3)) = some i) ↔
              (a i = i ∧ z i = i) := fun i => by
          change (some (a i) = some i ∧ some (z i) = some i) ↔ _; simp
        simp only [h, true_and, hno, hso, ↓reduceIte]; omega
      · have hn : ∀ x : Option (Fin 3),
            ¬(a ∈ H ∧ z ∈ H' ∧ a * z = z * a ∧ a • x = x ∧ z • x = x) :=
          fun _ ht => h ⟨ht.1, ht.2.1, ht.2.2.1⟩
        simp [h, hn]
    rw [hcH, hr] at hcf; exact Nat.eq_of_mul_eq_mul_left hp hcf
  classical
  have hh21 : ∀ g : Equiv.Perm (Fin 3), g ∈ s3H21 ↔ g 0 = 0 := fun _ => Iff.rfl
  exact ⟨hc0, hc0.isPositiveModule, hc6, hc6.isPositiveModule,
    fun H H' hp => ⟨hmp H H' hp, (hmp H H' hp).isPositiveModule⟩,
    hdc ⊥ ⊤ _ 2 (by simp [sym3List, Subgroup.mem_bot, hpe, Equiv.swap_apply_def])
      (by simp [sym3List]),
    hdc ⊥ s3H21 _ 3 (by simp [sym3List, Subgroup.mem_bot, hh21, hpe, Equiv.swap_apply_def])
      (by simp [sym3List, hh21, Equiv.swap_apply_def]),
    hdc s3H21 s3H21 _ 5 (by simp [sym3List, hh21, hpe, Equiv.swap_apply_def])
      (by simp [sym3List, hh21, Equiv.swap_apply_def]),
    hdc ⊤ ⊤ _ 5 (by simp [sym3List, hpe, Equiv.swap_apply_def]) (by simp [sym3List])⟩

lemma eps1Hom_mul (a b : AsymptoticHeckeG2) :
    (∑ c, ∑ r, asympMulG2 a b (.mid c r) *
      (midSlice1 c r (some 0) (some 0) - midSlice1 c r (some 0) (some 1))) =
    (∑ c, ∑ r, a (.mid c r) *
      (midSlice1 c r (some 0) (some 0) - midSlice1 c r (some 0) (some 1))) *
    (∑ c, ∑ r, b (.mid c r) *
      (midSlice1 c r (some 0) (some 0) - midSlice1 c r (some 0) (some 1))) := by
  let χ (c : Bool) (r : Fin 5) := midSlice1 c r (some 0) (some 0) - midSlice1 c r (some 0) (some 1)
  have hχ : ∀ b₁ k₁ b₂ k₂, χ b₁ k₁ * χ b₂ k₂ =
      ∑ c, ∑ r, (gammaG2 (.mid b₁ k₁) (.mid b₂ k₂) (.mid c r) : ℂ) * χ c r := fun b₁ k₁ b₂ k₂ => by
    let e1 (c : Bool) (r : Fin 5) : ℤ :=
      if c = true then if r = 0 ∨ r = 4 then 1 else if r = 2 then -1 else 0 else 0
    have hsn : ∀ a : Fin 3, (some a = (none : Option (Fin 3))) ↔ False := fun _ => by simp
    have he1 : ∀ c r, χ c r = (e1 c r : ℂ) := fun c r => by
      cases c <;> fin_cases r <;>
        (dsimp only [χ, midSlice1, e1]; norm_num [hsn, Option.some.injEq, Fin.ext_iff])
    have hcn : ∀ n : ℕ, (n : ℂ) = ((n : ℤ) : ℂ) := fun n => (Int.cast_natCast n).symm
    simp_rw [he1, hcn, ← Int.cast_mul, ← Int.cast_sum]
    exact congrArg (Int.cast : ℤ → ℂ)
      (by cases b₁ <;> cases b₂ <;> fin_cases k₁ <;> fin_cases k₂ <;> decide)
  have hL : (∑ c, ∑ r, asympMulG2 a b (.mid c r) * χ c r) =
      ∑ c, ∑ r, ∑ b₁, ∑ k₁, ∑ b₂, ∑ k₂, a (.mid b₁ k₁) * b (.mid b₂ k₂) *
        ((gammaG2 (.mid b₁ k₁) (.mid b₂ k₂) (.mid c r) : ℂ) * χ c r) :=
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ => by
      rw [asympMulG2_mid, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b₁ _ => by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k₁ _ => by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b₂ _ => by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k₂ _ => mul_assoc _ _ _
  have hR : (∑ b₁, ∑ k₁, a (.mid b₁ k₁) * χ b₁ k₁) * (∑ b₂, ∑ k₂, b (.mid b₂ k₂) * χ b₂ k₂) =
      ∑ b₁, ∑ k₁, ∑ b₂, ∑ k₂, ∑ c, ∑ r, a (.mid b₁ k₁) * b (.mid b₂ k₂) *
        ((gammaG2 (.mid b₁ k₁) (.mid b₂ k₂) (.mid c r) : ℂ) * χ c r) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b₂ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₂ _ => ?_
    rw [mul_mul_mul_comm, hχ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
  exact hL.trans ((sum4_reorder _).trans hR.symm)

lemma eps1Hom_one :
    (∑ c, ∑ r, asympOneG2 (.mid c r) *
      (midSlice1 c r (some 0) (some 0) - midSlice1 c r (some 0) (some 1))) = 1 := by
  have hsn : ∀ a : Fin 3, (some a = (none : Option (Fin 3))) ↔ False := fun _ => by simp
  have ha : ∀ c (r : Fin 5), asympOneG2 (.mid c r) = if r = 0 then 1 else 0 :=
    fun c r => by cases c <;> fin_cases r <;> rfl
  simp_rw [ha]; rw [Fintype.sum_bool, Fin.sum_univ_five, Fin.sum_univ_five]
  dsimp only [midSlice1]; norm_num [hsn, Option.some.injEq, Fin.ext_iff]

/-- Action of `J(W(G_2))` on the non-special `1`-dimensional reflection character `ε₁`. -/
noncomputable def eps1AlgHomG2 : AsymptoticHeckeG2 →ₐ[ℂ] ℂ where
  toFun a := ∑ c, ∑ r, a (.mid c r) *
    (midSlice1 c r (some 0) (some 0) - midSlice1 c r (some 0) (some 1))
  map_one' := eps1Hom_one
  map_mul' := eps1Hom_mul
  map_zero' := Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => zero_mul _
  map_add' a b :=
    (Finset.sum_congr rfl fun c _ =>
      (Finset.sum_congr rfl fun r _ => add_mul (a (.mid c r)) (b (.mid c r)) _).trans
        Finset.sum_add_distrib).trans Finset.sum_add_distrib
  commutes' c :=
    (Finset.sum_congr rfl fun i _ =>
      (Finset.sum_congr rfl fun r _ => mul_assoc c (asympOneG2 (.mid i r)) _).trans
        (Finset.mul_sum _ _ c).symm).trans
      ((Finset.mul_sum _ _ c).symm.trans ((congrArg (c * ·) eps1Hom_one).trans (mul_one c)))

lemma eps2Hom_mul (a b : AsymptoticHeckeG2) :
    (∑ c, ∑ r, asympMulG2 a b (.mid c r) * midSlice3 c r) =
    (∑ c, ∑ r, a (.mid c r) * midSlice3 c r) * (∑ c, ∑ r, b (.mid c r) * midSlice3 c r) := by
  have hL : (∑ c, ∑ r, asympMulG2 a b (.mid c r) * midSlice3 c r) =
      ∑ c, ∑ r, ∑ b₁, ∑ k₁, ∑ b₂, ∑ k₂, a (.mid b₁ k₁) * b (.mid b₂ k₂) *
        ((gammaG2 (.mid b₁ k₁) (.mid b₂ k₂) (.mid c r) : ℂ) * midSlice3 c r) :=
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ => by
      rw [asympMulG2_mid, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b₁ _ => by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k₁ _ => by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b₂ _ => by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k₂ _ => mul_assoc _ _ _
  have hR : (∑ b₁, ∑ k₁, a (.mid b₁ k₁) * midSlice3 b₁ k₁) *
        (∑ b₂, ∑ k₂, b (.mid b₂ k₂) * midSlice3 b₂ k₂) =
      ∑ b₁, ∑ k₁, ∑ b₂, ∑ k₂, ∑ c, ∑ r, a (.mid b₁ k₁) * b (.mid b₂ k₂) *
        ((gammaG2 (.mid b₁ k₁) (.mid b₂ k₂) (.mid c r) : ℂ) * midSlice3 c r) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b₂ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₂ _ => ?_
    rw [mul_mul_mul_comm, (midSlice_mul b₁ b₂ k₁ k₂).2.2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
  exact hL.trans ((sum4_reorder _).trans hR.symm)

lemma eps2Hom_one : (∑ c, ∑ r, asympOneG2 (.mid c r) * midSlice3 c r) = 1 := by
  have ha : ∀ c (r : Fin 5), asympOneG2 (.mid c r) = if r = 0 then 1 else 0 :=
    fun c r => by cases c <;> fin_cases r <;> rfl
  simp_rw [ha]; rw [Fintype.sum_bool, Fin.sum_univ_five, Fin.sum_univ_five]
  dsimp only [midSlice3]; norm_num [Fin.ext_iff]

/-- Action of `J(W(G_2))` on the non-special `1`-dimensional reflection character `ε₂`. -/
noncomputable def eps2AlgHomG2 : AsymptoticHeckeG2 →ₐ[ℂ] ℂ where
  toFun a := ∑ c, ∑ r, a (.mid c r) * midSlice3 c r
  map_one' := eps2Hom_one
  map_mul' := eps2Hom_mul
  map_zero' := Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => zero_mul _
  map_add' a b :=
    (Finset.sum_congr rfl fun c _ =>
      (Finset.sum_congr rfl fun r _ => add_mul (a (.mid c r)) (b (.mid c r)) _).trans
        Finset.sum_add_distrib).trans Finset.sum_add_distrib
  commutes' c :=
    (Finset.sum_congr rfl fun i _ =>
      (Finset.sum_congr rfl fun r _ => mul_assoc c (asympOneG2 (.mid i r)) _).trans
        (Finset.mul_sum _ _ c).symm).trans
      ((Finset.mul_sum _ _ c).symm.trans ((congrArg (c * ·) eps2Hom_one).trans (mul_one c)))

lemma v2Hom_mul (a b : AsymptoticHeckeG2) :
    (∑ c, ∑ r, asympMulG2 a b (.mid c r) • midSlice2 c r) =
    (∑ c, ∑ r, a (.mid c r) • midSlice2 c r) * (∑ c, ∑ r, b (.mid c r) • midSlice2 c r) := by
  have hL : (∑ c, ∑ r, asympMulG2 a b (.mid c r) • midSlice2 c r) =
      ∑ c, ∑ r, ∑ b₁, ∑ k₁, ∑ b₂, ∑ k₂, (a (.mid b₁ k₁) * b (.mid b₂ k₂) *
        (gammaG2 (.mid b₁ k₁) (.mid b₂ k₂) (.mid c r) : ℂ)) • midSlice2 c r :=
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ => by
      rw [asympMulG2_mid, Finset.sum_smul]
      refine Finset.sum_congr rfl fun b₁ _ => by
        rw [Finset.sum_smul]; refine Finset.sum_congr rfl fun k₁ _ => by
          rw [Finset.sum_smul]; refine Finset.sum_congr rfl fun b₂ _ => by
            rw [Finset.sum_smul]
  have hR : (∑ b₁, ∑ k₁, a (.mid b₁ k₁) • midSlice2 b₁ k₁) *
        (∑ b₂, ∑ k₂, b (.mid b₂ k₂) • midSlice2 b₂ k₂) =
      ∑ b₁, ∑ k₁, ∑ b₂, ∑ k₂, ∑ c, ∑ r, (a (.mid b₁ k₁) * b (.mid b₂ k₂) *
        (gammaG2 (.mid b₁ k₁) (.mid b₂ k₂) (.mid c r) : ℂ)) • midSlice2 c r := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b₂ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₂ _ => ?_
    rw [smul_mul_smul_comm, (midSlice_mul b₁ b₂ k₁ k₂).2.1, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ => smul_smul _ _ _
  exact hL.trans ((sum4_reorder _).trans hR.symm)

lemma v2Hom_one : (∑ c, ∑ r, asympOneG2 (.mid c r) • midSlice2 c r) = 1 :=
  Matrix.ext fun i j => by
    have ha : ∀ c (r : Fin 5), asympOneG2 (.mid c r) = if r = 0 then 1 else 0 :=
      fun c r => by cases c <;> fin_cases r <;> rfl
    have hms : ∀ (c : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ), (c • M) i j = c * M i j := fun _ _ => rfl
    simp_rw [Matrix.sum_apply, hms, ha, Fintype.sum_bool, Fin.sum_univ_five]
    fin_cases i <;> fin_cases j <;>
      (dsimp only [midSlice2]; norm_num [Matrix.one_apply, Fin.ext_iff])

/-- Action of `J(W(G_2))` on the non-special `2`-dimensional irreducible representation `V₂`. -/
noncomputable def v2AlgHomG2 : AsymptoticHeckeG2 →ₐ[ℂ] Module.End ℂ (Fin 2 → ℂ) where
  toFun a := Matrix.toLin' (∑ c, ∑ r, a (.mid c r) • midSlice2 c r)
  map_one' := (congrArg Matrix.toLin' v2Hom_one).trans Matrix.toLin'_one
  map_mul' a b := (congrArg Matrix.toLin' (v2Hom_mul a b)).trans (Matrix.toLin'_mul _ _)
  map_zero' := (congrArg Matrix.toLin'
    (Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => zero_smul ℂ _)).trans (map_zero _)
  map_add' a b := (congrArg Matrix.toLin'
    ((Finset.sum_congr rfl fun c _ =>
      (Finset.sum_congr rfl fun r _ => add_smul (a (.mid c r)) (b (.mid c r)) _).trans
        Finset.sum_add_distrib).trans Finset.sum_add_distrib)).trans (map_add _ _ _)
  commutes' c := (congrArg Matrix.toLin'
    ((Finset.sum_congr rfl fun i _ =>
      (Finset.sum_congr rfl fun r _ => mul_smul c (asympOneG2 (.mid i r)) _).trans
        Finset.smul_sum.symm).trans
      (Finset.smul_sum.symm.trans (congrArg (c • ·) v2Hom_one)))).trans
    ((map_smul Matrix.toLin' c 1).trans
      ((congrArg (c • ·) Matrix.toLin'_one).trans (Algebra.algebraMap_eq_smul_one c).symm))

/-- Non-special `1`-dimensional `J(W(G_2))`-module `ε₁` (`s₁ ↦ -1, s₂ ↦ 1`). -/
abbrev NonSpecialEps1G2 : Type := PullbackModule eps1AlgHomG2 ℂ
/-- Non-special `2`-dimensional `J(W(G_2))`-module `V₂` (`tr(s₁ s₂) = -1, tr(w₀) = 2`). -/
abbrev NonSpecialV2G2 : Type := PullbackModule v2AlgHomG2 (Fin 2 → ℂ)
/-- Non-special `1`-dimensional `J(W(G_2))`-module `ε₂` (`s₁ ↦ 1, s₂ ↦ -1`). -/
abbrev NonSpecialEps2G2 : Type := PullbackModule eps2AlgHomG2 ℂ

/-- **Failure of Positivity for All Three Non-Special Irreducible Representations `ε₁, V₂, ε₂` of
`W(G_2)` (Contrast with `weylG2_all_newReps_integrallyPositive`).**
None of `ε₁`, `V₂`, `ε₂` is positive over `(J(W(G_2)), {t_w})` (`tr(t_{s_2 s_1 s_2} | ε₁) = -1`,
`tr(t_{(s_1 s_2)² s_1} | V₂) = -1`, `tr(t_{s_1 s_2 s_1} | ε₂) = -1`), and `lusztigPsiG2` is a
bijective `ℂ`-algebra isomorphism `ℂ[W(G_2)] ≃ₐ[ℂ] J(W(G_2))`. -/
theorem weylG2_nonSpecial_irred_not_positive :
    Function.Bijective lusztigPsiG2 ∧
    (eps1AlgHomG2 (lusztigPsiG2 (ofWeylG2 (sGenG2 false))) = -1 ∧
     eps1AlgHomG2 (lusztigPsiG2 (ofWeylG2 (sGenG2 true))) = 1 ∧
     ¬IsPositiveModule AsymptoticHeckeG2 asymptoticBasisSetG2 NonSpecialEps1G2) ∧
    (LinearMap.trace ℂ (Fin 2 → ℂ)
        (v2AlgHomG2 (lusztigPsiG2 (ofWeylG2 (sGenG2 false * sGenG2 true)))) = -1 ∧
     LinearMap.trace ℂ (Fin 2 → ℂ) (v2AlgHomG2 (lusztigPsiG2 (ofWeylG2 .w0))) = 2 ∧
     ¬IsPositiveModule AsymptoticHeckeG2 asymptoticBasisSetG2 NonSpecialV2G2) ∧
    (eps2AlgHomG2 (lusztigPsiG2 (ofWeylG2 (sGenG2 false))) = 1 ∧
     eps2AlgHomG2 (lusztigPsiG2 (ofWeylG2 (sGenG2 true))) = -1 ∧
     ¬IsPositiveModule AsymptoticHeckeG2 asymptoticBasisSetG2 NonSpecialEps2G2) := by
  have htr1 : ∀ (φ : AsymptoticHeckeG2 →ₐ[ℂ] ℂ) (t : AsymptoticHeckeG2),
      LinearMap.trace ℂ (PullbackModule φ ℂ)
        (DistribSMul.toLinearMap ℂ (PullbackModule φ ℂ) t) = φ t := fun φ t => by
    have : DistribSMul.toLinearMap ℂ (PullbackModule φ ℂ) t = φ t • LinearMap.id :=
      LinearMap.ext fun _ => rfl
    have hfr : Module.finrank ℂ (PullbackModule φ ℂ) = 1 := Module.finrank_self ℂ
    rw [this, map_smul, LinearMap.trace_id, hfr, Nat.cast_one, smul_eq_mul, mul_one]
  have hneg : ∀ {r : ℝ}, (-1 : ℂ) = (r : ℂ) → 0 ≤ r → False := fun {r} he hr => by
    have : (-1 : ℝ) = r := Complex.ofReal_injective (by simpa using he); linarith
  have htr2 : ∀ A : Matrix (Fin 2) (Fin 2) ℂ,
      LinearMap.trace ℂ (Fin 2 → ℂ) (Matrix.toLin' A) = A 0 0 + A 1 1 := fun A => by
    rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 2))]
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.toLin'_apply, Matrix.mulVec]
  -- Bijectivity of `lusztigPsiG2 : ℂ[W(G_2)] →ₐ[ℂ] J(W(G_2))`: its image contains all 12 `t_w`
  -- since `ψ` is surjective onto `ℂ × M_2(V₁) × ℂ(ε₁) × M_2(V₂) × ℂ(ε₂) × ℂ` (dim 12)!
  have hbij : Function.Bijective lusztigPsiG2 := by
    have hinvL : ∀ w ∈ weylG2List, ∀ z ∈ weylG2List,
        (weylG2List.map fun u => invPsi12G2 w u * psiIntG2 u z).sum =
          if z = w then 12 else 0 := by decide
    have hmemL : ∀ x : WeylG2, x ∈ weylG2List := fun x => by
      cases x with | one => decide | w0 => decide | mid b k => cases b <;> fin_cases k <;> decide
    have hinv : ∀ w z : WeylG2, (∑ u : WeylG2, invPsi12G2 w u * psiIntG2 u z) =
        if z = w then 12 else 0 := fun w z => by
      rw [weylG2_sum_list]; exact hinvL w (hmemL w) z (hmemL z)
    have hsurj : Function.Surjective lusztigPsiG2 := fun a => by
      refine ⟨∑ w : WeylG2, ((12 : ℂ)⁻¹ * a w) •
          ∑ u : WeylG2, (invPsi12G2 w u : ℂ) • ofWeylG2 u, ?_⟩
      simp only [map_sum, map_smul, lusztigPsiG2_spec.1]
      have htw : ∀ w : WeylG2,
          (∑ u : WeylG2, (invPsi12G2 w u : ℂ) • lusztigPsiOnGroupG2 u) =
            (12 : ℂ) • tBasisG2 w := fun w => funext fun z => by
        simp_rw [lusztigPsiOnGroupG2_eq_int]
        change (∑ u : WeylG2, (invPsi12G2 w u : ℂ) * (psiIntG2 u z : ℂ)) =
          (12 : ℂ) * if z = w then 1 else 0
        simp_rw [← Int.cast_mul, ← Int.cast_sum, hinv w z]
        by_cases h : z = w <;> simp [h]
      simp_rw [htw, smul_smul]; funext z
      change (∑ w : WeylG2, ((12 : ℂ)⁻¹ * a w * 12) * if z = w then 1 else 0) = a z
      have hc : ∀ x : ℂ, (12 : ℂ)⁻¹ * x * 12 = x := fun x => by ring
      rw [Finset.sum_eq_single z]
      · rw [if_pos rfl, mul_one, hc]
      · intro w _ hw; rw [if_neg (Ne.symm hw), mul_zero]
      · intro hn; exact False.elim (hn (Finset.mem_univ z))
    have hinj : Function.Injective lusztigPsiG2 := by
      change Function.Injective lusztigPsiG2.toLinearMap
      rw [← LinearMap.ker_eq_bot]
      have hrk := LinearMap.finrank_range_add_finrank_ker lusztigPsiG2.toLinearMap
      have hfr : Module.finrank ℂ GroupAlgebraG2 = Module.finrank ℂ AsymptoticHeckeG2 := rfl
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, ← hfr] at hrk
      exact Submodule.finrank_eq_zero.mp (Nat.add_left_cancel (hrk.trans (add_zero _).symm))
    exact ⟨hinj, hsurj⟩
  have hsn : ∀ a : Fin 3, (some a = (none : Option (Fin 3))) ↔ False := fun _ => by simp
  have he1 : ∀ (c : Bool) (r : Fin 5),
      midSlice1 c r (some 0) (some 0) - midSlice1 c r (some 0) (some 1) =
        if c = true then if r = 0 ∨ r = 4 then 1 else if r = 2 then -1 else 0 else 0 :=
    fun c r => by
      cases c <;> fin_cases r <;>
        (dsimp only [midSlice1]; norm_num [hsn, Option.some.injEq, Fin.ext_iff])
  have hms : ∀ (c : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) i j, (c • M) i j = c * M i j :=
    fun _ _ _ _ => rfl
  have hpi : ∀ u w, (lusztigPsiOnGroupG2 u) w = (psiIntG2 u w : ℂ) :=
    fun u w => congrFun (lusztigPsiOnGroupG2_eq_int u) w
  have hm3 : ∀ c (r : Fin 5), midSlice3 c r =
      if c = false then if r = 0 ∨ r = 4 then 1 else if r = 2 then -1 else 0 else 0 :=
    fun c r => by
      cases c <;> fin_cases r
      exacts [by norm_num [show midSlice3 false 0 = 1 from rfl],
        by norm_num [Fin.ext_iff]; rfl,
        by norm_num [Fin.ext_iff]; rfl,
        by norm_num [Fin.ext_iff]; rfl,
        by norm_num [Fin.ext_iff]; rfl,
        rfl, rfl, rfl, rfl, rfl]
  have hm2 : ∀ c (r : Fin 5) (i : Fin 2), midSlice2 c r i i =
      if c = false ∧ i = 0 then (if r = 0 then 1 else if r = 4 then -1 else 0)
      else if c = true ∧ i = 1 then (if r = 0 then 1 else if r = 4 then -1 else 0) else 0 :=
    fun c r i => by
      cases c <;> fin_cases r <;> fin_cases i <;>
        (dsimp only [midSlice2]; norm_num [Matrix.zero_apply, Fin.ext_iff])
  have he1_def : ∀ a, eps1AlgHomG2 a = ∑ c, ∑ r, a (.mid c r) *
      (midSlice1 c r (some 0) (some 0) - midSlice1 c r (some 0) (some 1)) := fun _ => rfl
  refine ⟨hbij, ⟨?_, ?_, fun hp => ?_⟩, ⟨?_, ?_, fun hp => ?_⟩, ⟨?_, ?_, fun hp => ?_⟩⟩
  · rw [lusztigPsiG2_spec.1, he1_def]
    simp_rw [hpi, he1]; rw [Fintype.sum_bool, Fin.sum_univ_five, Fin.sum_univ_five]
    have v0 : psiIntG2 (sGenG2 false) (.mid true 0) = -1 := rfl
    have v2 : psiIntG2 (sGenG2 false) (.mid true 2) = 0 := rfl
    have v4 : psiIntG2 (sGenG2 false) (.mid true 4) = 0 := rfl
    norm_num [Fin.ext_iff, v0, v2, v4]
  · rw [lusztigPsiG2_spec.1, he1_def]
    simp_rw [hpi, he1]; rw [Fintype.sum_bool, Fin.sum_univ_five, Fin.sum_univ_five]
    have v0 : psiIntG2 (sGenG2 true) (.mid true 0) = 1 := rfl
    have v2 : psiIntG2 (sGenG2 true) (.mid true 2) = 0 := rfl
    have v4 : psiIntG2 (sGenG2 true) (.mid true 4) = 0 := rfl
    norm_num [Fin.ext_iff, v0, v2, v4]
  · rcases trace_nonneg_of_isPositiveModule hp ⟨.mid true 2, rfl⟩ with ⟨r, hr, he⟩
    rw [htr1] at he
    have hv : eps1AlgHomG2 (tBasisG2 (.mid true 2)) = -1 := by
      rw [he1_def]; simp_rw [tBasisG2_val, he1]
      rw [Fintype.sum_bool, Fin.sum_univ_five, Fin.sum_univ_five]; norm_num [Fin.ext_iff]
    exact hneg (hv.symm.trans he) hr
  · have hm : sGenG2 false * sGenG2 true = .mid false 1 := rfl
    rw [hm, lusztigPsiG2_spec.1]
    change LinearMap.trace ℂ (Fin 2 → ℂ) (Matrix.toLin' _) = -1; rw [htr2]
    have v0 : psiIntG2 (.mid false 1) (.mid false 0) = 0 := rfl
    have v1 : psiIntG2 (.mid false 1) (.mid false 4) = 0 := rfl
    have v2 : psiIntG2 (.mid false 1) (.mid true 0) = -1 := rfl
    have v3 : psiIntG2 (.mid false 1) (.mid true 4) = 0 := rfl
    simp_rw [Matrix.sum_apply, hms, hpi, hm2, Fintype.sum_bool, Fin.sum_univ_five]
    norm_num [Fin.ext_iff, v0, v1, v2, v3]
  · rw [lusztigPsiG2_spec.1]
    change LinearMap.trace ℂ (Fin 2 → ℂ) (Matrix.toLin' _) = 2; rw [htr2]
    have v0 : psiIntG2 .w0 (.mid false 0) = 0 := rfl
    have v1 : psiIntG2 .w0 (.mid false 4) = -1 := rfl
    have v2 : psiIntG2 .w0 (.mid true 0) = 0 := rfl
    have v3 : psiIntG2 .w0 (.mid true 4) = -1 := rfl
    simp_rw [Matrix.sum_apply, hms, hpi, hm2, Fintype.sum_bool, Fin.sum_univ_five]
    norm_num [Fin.ext_iff, v0, v1, v2, v3]
  · rcases trace_nonneg_of_isPositiveModule hp ⟨.mid false 4, rfl⟩ with ⟨r, hr, he⟩
    have hv : LinearMap.trace ℂ NonSpecialV2G2
        (DistribSMul.toLinearMap ℂ NonSpecialV2G2 (tBasisG2 (.mid false 4))) = -1 := by
      change LinearMap.trace ℂ (Fin 2 → ℂ) (Matrix.toLin' _) = -1; rw [htr2]
      simp_rw [Matrix.sum_apply, hms, tBasisG2_val, hm2, Fintype.sum_bool, Fin.sum_univ_five]
      norm_num [Fin.ext_iff]
    exact hneg (hv.symm.trans he) hr
  · rw [lusztigPsiG2_spec.1]
    change (∑ c, ∑ r, (lusztigPsiOnGroupG2 (.mid false 0)) (.mid c r) * midSlice3 c r) = 1
    have : ∀ c (r : Fin 5), psiIntG2 (.mid false 0) (.mid c r) =
        if c = false ∧ r = 0 then 1 else if c = false ∧ r = 1 then 1
        else if c = true ∧ r = 0 then -1 else 0 :=
      fun c r => by cases c <;> fin_cases r <;> decide
    simp_rw [hpi, this, hm3]; rw [Fintype.sum_bool, Fin.sum_univ_five, Fin.sum_univ_five]
    norm_num [Fin.ext_iff]
  · rw [lusztigPsiG2_spec.1]
    change (∑ c, ∑ r, (lusztigPsiOnGroupG2 (.mid true 0)) (.mid c r) * midSlice3 c r) = -1
    have : ∀ c (r : Fin 5), psiIntG2 (.mid true 0) (.mid c r) =
        if c = true ∧ r = 0 then 1 else if c = true ∧ r = 1 then 1
        else if c = false ∧ r = 0 then -1 else 0 :=
      fun c r => by cases c <;> fin_cases r <;> decide
    simp_rw [hpi, this, hm3]; rw [Fintype.sum_bool, Fin.sum_univ_five, Fin.sum_univ_five]
    norm_num [Fin.ext_iff]
  · rcases trace_nonneg_of_isPositiveModule hp ⟨.mid false 2, rfl⟩ with ⟨r, hr, he⟩
    rw [htr1] at he
    have hv : eps2AlgHomG2 (tBasisG2 (.mid false 2)) = -1 := by
      change (∑ c, ∑ r, tBasisG2 (.mid false 2) (.mid c r) * midSlice3 c r) = -1
      simp_rw [tBasisG2_val, hm3]; rw [Fintype.sum_bool, Fin.sum_univ_five, Fin.sum_univ_five]
      norm_num [Fin.ext_iff]
    exact hneg (hv.symm.trans he) hr

end Arxiv251021499

end
