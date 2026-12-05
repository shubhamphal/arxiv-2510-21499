/-
Copyright (c) 2026 Shubham Milind Phal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shubham Milind Phal, Gemini (Google DeepMind)
-/
module

public import Challenge.EquivariantKTheory

/-!
# Challenge declarations for type-`G_2` asymptotic Hecke positivity

Root statement-only challenge module mirroring `Arxiv251021499`.
-/

@[expose] public section

namespace Arxiv251021499

open scoped TensorProduct

inductive WeylG2 : Type
  | one : WeylG2
  | mid : Bool → Fin 5 → WeylG2
  | w0 : WeylG2
  deriving DecidableEq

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

lemma weylG2_left_inv (w : WeylG2) : dihedralToWeylG2 (weylG2ToDihedral w) = w := sorry

lemma weylG2_right_inv (p : Fin 6 × Bool) : weylG2ToDihedral (dihedralToWeylG2 p) = p := sorry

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
      (dihedralToWeylG2 (dihMul (weylG2ToDihedral b) (weylG2ToDihedral c))))) := sorry

lemma weylG2_one_mul (a : WeylG2) :
    dihedralToWeylG2 (dihMul (weylG2ToDihedral .one) (weylG2ToDihedral a)) = a := sorry

lemma weylG2_mul_one (a : WeylG2) :
    dihedralToWeylG2 (dihMul (weylG2ToDihedral a) (weylG2ToDihedral .one)) = a := sorry

lemma weylG2_inv_mul (a : WeylG2) :
    dihedralToWeylG2 (dihMul (weylG2ToDihedral
      (dihedralToWeylG2 (dihInv (weylG2ToDihedral a)))) (weylG2ToDihedral a)) = .one := sorry

instance instGroupWeylG2 : Group WeylG2 where
  mul a b := dihedralToWeylG2 (dihMul (weylG2ToDihedral a) (weylG2ToDihedral b))
  one := .one
  inv a := dihedralToWeylG2 (dihInv (weylG2ToDihedral a))
  mul_assoc := weylG2_mul_assoc
  one_mul := weylG2_one_mul
  mul_one := weylG2_mul_one
  inv_mul_cancel := weylG2_inv_mul

def sGenG2 (b : Bool) : WeylG2 := .mid b 0

def lengthG2 : WeylG2 → ℕ
  | .one => 0
  | .mid _ k => k.1 + 1
  | .w0 => 6

theorem weylG2_coxeter_relations :
    Fintype.card WeylG2 = 12 ∧
    sGenG2 false * sGenG2 false = 1 ∧
    sGenG2 true * sGenG2 true = 1 ∧
    (sGenG2 false * sGenG2 true) ^ 3 = .w0 ∧
    (sGenG2 true * sGenG2 false) ^ 3 = .w0 := sorry

abbrev LaurentZ : Type := ℤ →₀ ℤ

noncomputable def vPow (n : ℤ) : LaurentZ := Finsupp.single n 1

noncomputable def laurentMul (p q : LaurentZ) : LaurentZ :=
  p.sum fun a c => q.sum fun b d => Finsupp.single (a + b) (c * d)

noncomputable def barLaurent (p : LaurentZ) : LaurentZ := p.sum fun a c => Finsupp.single (-a) c

def evalOneLaurent (p : LaurentZ) : ℤ := p.sum fun _ c => c

lemma laurentMul_zero_l (q : LaurentZ) : laurentMul 0 q = 0 := sorry

lemma laurentMul_zero_r (p : LaurentZ) : laurentMul p 0 = 0 := sorry

lemma laurentMul_add_l (p₁ p₂ q : LaurentZ) :
    laurentMul (p₁ + p₂) q = laurentMul p₁ q + laurentMul p₂ q := sorry

lemma laurentMul_add_r (p q₁ q₂ : LaurentZ) :
    laurentMul p (q₁ + q₂) = laurentMul p q₁ + laurentMul p q₂ := sorry

lemma laurentMul_comm (p q : LaurentZ) : laurentMul p q = laurentMul q p := sorry

lemma laurentMul_assoc (p q r : LaurentZ) :
    laurentMul (laurentMul p q) r = laurentMul p (laurentMul q r) := sorry

lemma laurentMul_one_l (p : LaurentZ) : laurentMul (vPow 0) p = p := sorry

noncomputable instance instCommRingLaurentZ : CommRing LaurentZ :=
  { (inferInstance : AddCommGroup LaurentZ) with
    mul := laurentMul, one := vPow 0, zero_mul := laurentMul_zero_l, mul_zero := laurentMul_zero_r,
    left_distrib := laurentMul_add_r, right_distrib := laurentMul_add_l,
    mul_assoc := laurentMul_assoc, mul_comm := laurentMul_comm, one_mul := laurentMul_one_l,
    mul_one := fun p => (laurentMul_comm p (vPow 0)).trans (laurentMul_one_l p) }

def HeckeG2 : Type := WeylG2 → LaurentZ

noncomputable instance instAddCommGroupHeckeG2 : AddCommGroup HeckeG2 :=
  inferInstanceAs (AddCommGroup (WeylG2 → LaurentZ))

noncomputable instance instModuleLaurentHeckeG2 : Module LaurentZ HeckeG2 :=
  inferInstanceAs (Module LaurentZ (WeylG2 → LaurentZ))

noncomputable def stdHeckeG2 (w : WeylG2) : HeckeG2 := fun y => if y = w then 1 else 0

lemma heckeGenLeft_add (b : Bool) (f g : HeckeG2) :
    (fun y => (f + g) (sGenG2 b * y) + if lengthG2 (sGenG2 b * y) < lengthG2 y then
      (vPow 1 - vPow (-1)) * (f + g) y else 0) =
    (fun y => f (sGenG2 b * y) + if lengthG2 (sGenG2 b * y) < lengthG2 y then
      (vPow 1 - vPow (-1)) * f y else 0) +
    (fun y => g (sGenG2 b * y) + if lengthG2 (sGenG2 b * y) < lengthG2 y then
      (vPow 1 - vPow (-1)) * g y else 0) := sorry

lemma heckeGenLeft_smul (b : Bool) (r : LaurentZ) (f : HeckeG2) :
    (fun y => (r • f) (sGenG2 b * y) + if lengthG2 (sGenG2 b * y) < lengthG2 y then
      (vPow 1 - vPow (-1)) * (r • f) y else 0) =
    r • (fun y => f (sGenG2 b * y) + if lengthG2 (sGenG2 b * y) < lengthG2 y then
      (vPow 1 - vPow (-1)) * f y else 0) := sorry

noncomputable def heckeGenLeft (b : Bool) : HeckeG2 →ₗ[LaurentZ] HeckeG2 where
  toFun f y := f (sGenG2 b * y) +
    if lengthG2 (sGenG2 b * y) < lengthG2 y then (vPow 1 - vPow (-1)) * f y else 0
  map_add' := heckeGenLeft_add b
  map_smul' := heckeGenLeft_smul b

noncomputable def heckeAltLeft : Bool → ℕ → (HeckeG2 →ₗ[LaurentZ] HeckeG2)
  | _, 0 => LinearMap.id
  | b, n + 1 => (heckeGenLeft b).comp (heckeAltLeft (!b) n)

noncomputable def heckeWordLeft : WeylG2 → (HeckeG2 →ₗ[LaurentZ] HeckeG2)
  | .one => LinearMap.id
  | .mid b k => heckeAltLeft b (k.1 + 1)
  | .w0 => heckeAltLeft false 6

noncomputable def heckeEndOf (f : HeckeG2) : HeckeG2 →ₗ[LaurentZ] HeckeG2 :=
  ∑ w : WeylG2, f w • heckeWordLeft w

lemma heckeEndOf_apply_one (f : HeckeG2) : heckeEndOf f (stdHeckeG2 .one) = f := sorry

lemma hecke_mul_assoc (f g h : HeckeG2) :
    heckeEndOf (heckeEndOf f g) h = heckeEndOf f (heckeEndOf g h) := sorry

lemma hecke_one_mul (f : HeckeG2) : heckeEndOf (stdHeckeG2 .one) f = f := sorry

lemma hecke_add_mul (f₁ f₂ g : HeckeG2) :
    heckeEndOf (f₁ + f₂) g = heckeEndOf f₁ g + heckeEndOf f₂ g := sorry

lemma hecke_zero_mul (g : HeckeG2) : heckeEndOf 0 g = 0 := sorry

noncomputable instance instRingHeckeG2 : Ring HeckeG2 :=
  { instAddCommGroupHeckeG2 with
    mul := fun f g => heckeEndOf f g, one := stdHeckeG2 .one, one_mul := hecke_one_mul,
    mul_one := heckeEndOf_apply_one, mul_assoc := hecke_mul_assoc,
    left_distrib := fun f g₁ g₂ => map_add (heckeEndOf f) g₁ g₂, right_distrib := hecke_add_mul,
    zero_mul := hecke_zero_mul, mul_zero := fun f => map_zero (heckeEndOf f) }

theorem heckeG2_quadratic_and_braid :
    (∀ b : Bool,
      (stdHeckeG2 (sGenG2 b) - vPow 1 • (1 : HeckeG2)) *
        (stdHeckeG2 (sGenG2 b) + vPow (-1) • (1 : HeckeG2)) = 0) ∧
    (stdHeckeG2 (sGenG2 false) * stdHeckeG2 (sGenG2 true)) ^ 3 = stdHeckeG2 .w0 ∧
    (stdHeckeG2 (sGenG2 true) * stdHeckeG2 (sGenG2 false)) ^ 3 = stdHeckeG2 .w0 := sorry

noncomputable def klBasisG2 (w : WeylG2) : HeckeG2 :=
  fun y => if y = w ∨ lengthG2 y < lengthG2 w then
    vPow ((lengthG2 y : ℤ) - (lengthG2 w : ℤ)) else 0

noncomputable def barAltG2 : Bool → ℕ → HeckeG2
  | _, 0 => stdHeckeG2 .one
  | b, n + 1 => heckeGenLeft b (barAltG2 (!b) n) - (vPow 1 - vPow (-1)) • barAltG2 (!b) n

noncomputable def barHeckeG2 (f : HeckeG2) : HeckeG2 :=
  ∑ w : WeylG2, barLaurent (f w) •
    match w with
    | .one => stdHeckeG2 .one
    | .mid b k => barAltG2 b (k.1 + 1)
    | .w0 => barAltG2 false 6

theorem klBasisG2_bar_and_degree (w : WeylG2) :
    barHeckeG2 (klBasisG2 w) = klBasisG2 w ∧
    klBasisG2 w w = 1 ∧
    (∀ (y : WeylG2) (n : ℤ), y ≠ w → klBasisG2 w y n ≠ 0 → lengthG2 y < lengthG2 w ∧ n < 0) := sorry

def aFnG2 : WeylG2 → ℕ
  | .one => 0
  | .mid _ _ => 1
  | .w0 => 6

def endGenG2 (b : Bool) (k : Fin 5) : Bool := if k.1 % 2 = 0 then b else !b

def verlindeG2 (k q r : Fin 5) : Bool :=
  (k.1 ≤ q.1 + r.1) && (q.1 ≤ k.1 + r.1) && (r.1 ≤ k.1 + q.1) &&
    (k.1 + q.1 + r.1 ≤ 8) && ((k.1 + q.1 + r.1) % 2 == 0)

def gammaG2 : WeylG2 → WeylG2 → WeylG2 → ℕ
  | .one, .one, .one => 1
  | .w0, .w0, .w0 => 1
  | .mid b k, .mid j q, .mid c r =>
      if c = b ∧ j = endGenG2 b k ∧ verlindeG2 k q r = true then 1 else 0
  | _, _, _ => 0

theorem heckeG2_kl_aFn_and_gamma :
    (∀ x y : WeylG2, ∃! h : WeylG2 → LaurentZ,
      klBasisG2 x * klBasisG2 y = ∑ z : WeylG2, h z • klBasisG2 z) ∧
    (∀ (x y : WeylG2) (h : WeylG2 → LaurentZ),
      klBasisG2 x * klBasisG2 y = ∑ z : WeylG2, h z • klBasisG2 z →
        ∀ z : WeylG2, (∀ n : ℤ, h z n ≠ 0 → n ≤ (aFnG2 z : ℤ)) ∧
          h z (aFnG2 z : ℤ) = (gammaG2 x y z : ℤ)) ∧
    (∀ z : WeylG2, ∃ x y : WeylG2, gammaG2 x y z ≠ 0) ∧
    (∀ d : WeylG2, klBasisG2 d .one (-(aFnG2 d : ℤ)) ≠ 0 ↔
      d = .one ∨ d = sGenG2 false ∨ d = sGenG2 true ∨ d = .w0) := sorry

def AsymptoticHeckeG2 : Type := WeylG2 → ℂ

noncomputable instance instAddCommGroupAsympG2 : AddCommGroup AsymptoticHeckeG2 :=
  inferInstanceAs (AddCommGroup (WeylG2 → ℂ))

noncomputable instance instModuleComplexAsympG2 : Module ℂ AsymptoticHeckeG2 :=
  inferInstanceAs (Module ℂ (WeylG2 → ℂ))

instance instFiniteAsympG2 : Module.Finite ℂ AsymptoticHeckeG2 :=
  inferInstanceAs (Module.Finite ℂ (WeylG2 → ℂ))

def tBasisG2 (w : WeylG2) : AsymptoticHeckeG2 := fun z => if z = w then 1 else 0

def asymptoticBasisSetG2 : Set AsymptoticHeckeG2 := Set.range tBasisG2

noncomputable def asympMulG2 (a b : AsymptoticHeckeG2) : AsymptoticHeckeG2 :=
  fun z => ∑ x : WeylG2, ∑ y : WeylG2, a x * b y * (gammaG2 x y z : ℂ)

def asympOneG2 : AsymptoticHeckeG2
  | .one => 1 | .mid _ 0 => 1 | .w0 => 1 | _ => 0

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

def midSlice3 : Bool → Fin 5 → ℂ
  | false, 0 => 1 | false, 2 => -1 | false, 4 => 1 | _, _ => 0

lemma asympG2_assoc (a b c : AsymptoticHeckeG2) :
    asympMulG2 (asympMulG2 a b) c = asympMulG2 a (asympMulG2 b c) := sorry

lemma asympG2_one_mul (a : AsymptoticHeckeG2) : asympMulG2 asympOneG2 a = a := sorry

lemma asympG2_mul_one (a : AsymptoticHeckeG2) : asympMulG2 a asympOneG2 = a := sorry

lemma asympG2_add_r (a b c : AsymptoticHeckeG2) :
    asympMulG2 a (b + c) = asympMulG2 a b + asympMulG2 a c := sorry

lemma asympG2_add_l (a b c : AsymptoticHeckeG2) :
    asympMulG2 (a + b) c = asympMulG2 a c + asympMulG2 b c := sorry

lemma asympG2_zero_l (a : AsymptoticHeckeG2) : asympMulG2 0 a = 0 := sorry

lemma asympG2_zero_r (a : AsymptoticHeckeG2) : asympMulG2 a 0 = 0 := sorry

noncomputable instance instRingAsympG2 : Ring AsymptoticHeckeG2 :=
  { instAddCommGroupAsympG2 with
    mul := asympMulG2, one := asympOneG2, mul_assoc := asympG2_assoc,
    one_mul := asympG2_one_mul, mul_one := asympG2_mul_one, left_distrib := asympG2_add_r,
    right_distrib := asympG2_add_l, zero_mul := asympG2_zero_l, mul_zero := asympG2_zero_r }

lemma asympG2_smul_l (c : ℂ) (a b : AsymptoticHeckeG2) :
    c • asympMulG2 a b = asympMulG2 (c • a) b := sorry

lemma asympG2_smul_r (c : ℂ) (a b : AsymptoticHeckeG2) :
    c • asympMulG2 a b = asympMulG2 a (c • b) := sorry

noncomputable instance instAlgebraAsympG2 : Algebra ℂ AsymptoticHeckeG2 :=
  Algebra.ofModule (fun c a b => (asympG2_smul_l c a b).symm)
    (fun c a b => (asympG2_smul_r c a b).symm)

theorem tBasisG2_mul_and_one :
    (∀ x y : WeylG2, tBasisG2 x * tBasisG2 y = ∑ z, (gammaG2 x y z : ℂ) • tBasisG2 z) ∧
    (1 : AsymptoticHeckeG2) =
      tBasisG2 .one + tBasisG2 (sGenG2 false) + tBasisG2 (sGenG2 true) + tBasisG2 .w0 := sorry

instance instMulActionSym3Option : MulAction (Equiv.Perm (Fin 3)) (Option (Fin 3)) where
  smul σ x := x.map σ
  one_smul x := Option.casesOn x rfl fun _ => rfl
  mul_smul _ _ x := Option.casesOn x rfl fun _ => rfl

lemma cellZeroProj_mul (a b : AsymptoticHeckeG2) :
    asympMulG2 a b .one = a .one * b .one := sorry

lemma cellTopProj_mul (a b : AsymptoticHeckeG2) :
    asympMulG2 a b .w0 = a .w0 * b .w0 := sorry

noncomputable def cellZeroAlgHomG2 : AsymptoticHeckeG2 →ₐ[ℂ] ℂ where
  toFun a := a .one
  map_one' := rfl
  map_mul' := cellZeroProj_mul
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' := mul_one

noncomputable def cellTopAlgHomG2 : AsymptoticHeckeG2 →ₐ[ℂ] ℂ where
  toFun a := a .w0
  map_one' := rfl
  map_mul' := cellTopProj_mul
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' := mul_one

noncomputable def s3SignRep (K : Subgroup (Equiv.Perm (Fin 3))) : ComplexRep ↥K where
  space := ℂ
  instAddCommGroup := inferInstance
  instModule := inferInstance
  instFinite := inferInstance
  rho :=
    { toFun := fun g => ((Equiv.Perm.sign g.1 : ℤ) : ℂ) • LinearMap.id
      map_one' := (congrArg (fun u : ℤˣ => ((u : ℤ) : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ))
        Equiv.Perm.sign.map_one).trans
        ((congrArg (· • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) Int.cast_one).trans (one_smul ℂ _))
      map_mul' := fun g₁ g₂ =>
        (congrArg (fun u : ℤˣ => ((u : ℤ) : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ))
          (Equiv.Perm.sign.map_mul g₁.1 g₂.1)).trans
          (LinearMap.ext fun z => (congrArg (· * z)
            ((congrArg (Int.cast : ℤ → ℂ) (Units.val_mul _ _)).trans
              (Int.cast_mul _ _))).trans (mul_assoc _ _ z)) }

def s3StdVec : Fin 3 → Fin 2 → ℂ | 0 => ![1, 0] | 1 => ![0, 1] | 2 => ![-1, -1]

noncomputable def s3StdAct (σ : Equiv.Perm (Fin 3)) : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun v := v 0 • s3StdVec (σ 0) + v 1 • s3StdVec (σ 1)
  map_add' u v := (congrArg₂ (· + ·) (add_smul (u 0) (v 0) _) (add_smul (u 1) (v 1) _)).trans
    (add_add_add_comm _ _ _ _)
  map_smul' c v := (congrArg₂ (· + ·) (mul_smul c (v 0) _) (mul_smul c (v 1) _)).trans
    (smul_add c _ _).symm

lemma s3StdAct_one : s3StdAct 1 = LinearMap.id := sorry

lemma s3StdAct_mul (σ τ : Equiv.Perm (Fin 3)) :
    s3StdAct (σ * τ) = (s3StdAct σ).comp (s3StdAct τ) := sorry

noncomputable def s3StdRep (K : Subgroup (Equiv.Perm (Fin 3))) : ComplexRep ↥K where
  space := Fin 2 → ℂ
  instAddCommGroup := inferInstance
  instModule := inferInstance
  instFinite := inferInstance
  rho := ⟨⟨fun g => s3StdAct g.1, s3StdAct_one⟩, fun g₁ g₂ => s3StdAct_mul g₁.1 g₂.1⟩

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

lemma g2MidMap_mul (f g : AsymptoticHeckeG2) :
    (∑ c, ∑ r, asympMulG2 f g (.mid c r) • KGAlgebra.classOf (g2IrredBundle c r)) =
    (∑ b₁, ∑ k₁, f (.mid b₁ k₁) • KGAlgebra.classOf (g2IrredBundle b₁ k₁)) *
    (∑ b₂, ∑ k₂, g (.mid b₂ k₂) • KGAlgebra.classOf (g2IrredBundle b₂ k₂)) := sorry

lemma g2MidMap_one :
    (∑ c, ∑ r, asympOneG2 (.mid c r) • KGAlgebra.classOf (g2IrredBundle c r)) =
      (1 : KGAlgebra (Equiv.Perm (Fin 3)) (Option (Fin 3))) := sorry

noncomputable def cellMidAlgHomG2 :
    AsymptoticHeckeG2 →ₐ[ℂ] KGAlgebra (Equiv.Perm (Fin 3)) (Option (Fin 3)) where
  toFun f := ∑ b : Bool, ∑ k : Fin 5, f (.mid b k) • KGAlgebra.classOf (g2IrredBundle b k)
  map_one' := g2MidMap_one
  map_mul' := g2MidMap_mul
  map_zero' := Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => zero_smul _ _
  map_add' f g :=
    (Finset.sum_congr rfl fun b _ =>
      (Finset.sum_congr rfl fun k _ => add_smul (f (.mid b k)) (g (.mid b k)) _).trans
        Finset.sum_add_distrib).trans Finset.sum_add_distrib
  commutes' c :=
    (Finset.sum_congr rfl fun b _ =>
      (Finset.sum_congr rfl fun k _ => mul_smul c (asympOneG2 (.mid b k)) _).trans
        Finset.smul_sum.symm).trans
      (Finset.smul_sum.symm.trans
        ((congrArg (c • ·) g2MidMap_one).trans (Algebra.algebraMap_eq_smul_one c).symm))

theorem asymptoticHeckeG2_equiv_KGAlgebra :
    Function.Bijective (fun a : AsymptoticHeckeG2 =>
      (cellZeroAlgHomG2 a, cellMidAlgHomG2 a, cellTopAlgHomG2 a)) ∧
    (∀ (b : Bool) (k : Fin 5),
      cellMidAlgHomG2 (tBasisG2 (.mid b k)) ∈
        canonicalBasisSet (Equiv.Perm (Fin 3)) (Option (Fin 3))) ∧
    cellMidAlgHomG2 '' {tBasisG2 (.mid b k) | (b : Bool) (k : Fin 5)} =
      canonicalBasisSet (Equiv.Perm (Fin 3)) (Option (Fin 3)) ∧
    cellMidAlgHomG2 (tBasisG2 .one) = 0 ∧
    cellMidAlgHomG2 (tBasisG2 .w0) = 0 := sorry

noncomputable def psiGenG2 (b : Bool) : AsymptoticHeckeG2 :=
  -tBasisG2 .one + tBasisG2 (.mid b 0) - tBasisG2 (.mid (!b) 0) +
    tBasisG2 (.mid b 1) + tBasisG2 .w0

noncomputable def psiAltG2 : Bool → ℕ → AsymptoticHeckeG2
  | _, 0 => 1
  | b, n + 1 => psiGenG2 b * psiAltG2 (!b) n

noncomputable def lusztigPsiOnGroupG2 : WeylG2 → AsymptoticHeckeG2
  | .one => 1
  | .mid b k => psiAltG2 b (k.1 + 1)
  | .w0 => psiAltG2 false 6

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
    grpMulG2 (grpMulG2 f g) h = grpMulG2 f (grpMulG2 g h) := sorry

lemma grpMulG2_one_l (f : GroupAlgebraG2) : grpMulG2 grpOneG2 f = f := sorry

lemma grpMulG2_one_r (f : GroupAlgebraG2) : grpMulG2 f grpOneG2 = f := sorry

lemma grpMulG2_add_l (f₁ f₂ g : GroupAlgebraG2) :
    grpMulG2 (f₁ + f₂) g = grpMulG2 f₁ g + grpMulG2 f₂ g := sorry

lemma grpMulG2_add_r (f g₁ g₂ : GroupAlgebraG2) :
    grpMulG2 f (g₁ + g₂) = grpMulG2 f g₁ + grpMulG2 f g₂ := sorry

lemma grpMulG2_zero_l (g : GroupAlgebraG2) : grpMulG2 0 g = 0 := sorry

lemma grpMulG2_zero_r (f : GroupAlgebraG2) : grpMulG2 f 0 = 0 := sorry

noncomputable instance instRingGroupAlgG2 : Ring GroupAlgebraG2 :=
  { instAddCommGroupGroupAlgG2 with
    mul := grpMulG2, one := grpOneG2, mul_assoc := grpMulG2_assoc,
    one_mul := grpMulG2_one_l, mul_one := grpMulG2_one_r, left_distrib := grpMulG2_add_r,
    right_distrib := grpMulG2_add_l, zero_mul := grpMulG2_zero_l, mul_zero := grpMulG2_zero_r }

lemma grpAlgG2_smul_l (c : ℂ) (f g : GroupAlgebraG2) :
    c • grpMulG2 f g = grpMulG2 (c • f) g := sorry

lemma grpAlgG2_smul_r (c : ℂ) (f g : GroupAlgebraG2) :
    c • grpMulG2 f g = grpMulG2 f (c • g) := sorry

noncomputable instance instAlgebraGroupAlgG2 : Algebra ℂ GroupAlgebraG2 :=
  Algebra.ofModule (fun c a b => (grpAlgG2_smul_l c a b).symm)
    (fun c a b => (grpAlgG2_smul_r c a b).symm)

def ofWeylG2 (w : WeylG2) : GroupAlgebraG2 := fun u => if u = w then 1 else 0

lemma lusztigPsiG2_mul (f g : GroupAlgebraG2) :
    (∑ w, grpMulG2 f g w • lusztigPsiOnGroupG2 w) =
      (∑ u, f u • lusztigPsiOnGroupG2 u) * (∑ v, g v • lusztigPsiOnGroupG2 v) := sorry

lemma lusztigPsiG2_one :
    (∑ w, grpOneG2 w • lusztigPsiOnGroupG2 w) = (1 : AsymptoticHeckeG2) := sorry

lemma lusztigPsiG2_comm (c : ℂ) :
    (∑ w, (algebraMap ℂ GroupAlgebraG2 c) w • lusztigPsiOnGroupG2 w) =
      algebraMap ℂ AsymptoticHeckeG2 c := sorry

noncomputable def lusztigPsiG2 : GroupAlgebraG2 →ₐ[ℂ] AsymptoticHeckeG2 where
  toFun f := ∑ w : WeylG2, f w • lusztigPsiOnGroupG2 w
  map_one' := lusztigPsiG2_one
  map_mul' := lusztigPsiG2_mul
  map_zero' := Finset.sum_eq_zero fun _ _ => zero_smul _ _
  map_add' f g :=
    (Finset.sum_congr rfl fun w _ => add_smul (f w) (g w) _).trans Finset.sum_add_distrib
  commutes' := lusztigPsiG2_comm

theorem lusztigPsiG2_spec :
    (∀ u : WeylG2, lusztigPsiG2 (ofWeylG2 u) = lusztigPsiOnGroupG2 u) ∧
    (∀ u v : WeylG2, ofWeylG2 (u * v) = ofWeylG2 u * ofWeylG2 v) ∧
    (∀ b : Bool, ∀ hs : WeylG2 → WeylG2 → LaurentZ,
      (∀ d, klBasisG2 (sGenG2 b) * klBasisG2 d = ∑ z, hs d z • klBasisG2 z) →
      lusztigPsiG2 (ofWeylG2 (sGenG2 b)) =
        ∑ z, ((∑ d ∈ ({.one, sGenG2 false, sGenG2 true, .w0} : Finset WeylG2),
          if aFnG2 z = aFnG2 d then evalOneLaurent (hs d z) - (if z = d then 1 else 0)
          else 0 : ℤ) : ℂ) • tBasisG2 z) := sorry

abbrev NewRepG2_c0 : Type := PullbackModule cellZeroAlgHomG2 ℂ

abbrev NewRepG2_c6 : Type := PullbackModule cellTopAlgHomG2 ℂ

abbrev NewRepG2_mid (H H' : Subgroup (Equiv.Perm (Fin 3))) (hpair : IsNormalPair H H') : Type 1 :=
  PullbackModule cellMidAlgHomG2
    (LusztigNewModule (Equiv.Perm (Fin 3)) (Option (Fin 3)) H H' hpair)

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
    Module.finrank ℂ (NewRepG2_mid ⊤ ⊤ (isNormalPair_self ⊤)) = 5 := sorry

lemma eps1Hom_mul (a b : AsymptoticHeckeG2) :
    (∑ c, ∑ r, asympMulG2 a b (.mid c r) *
      (midSlice1 c r (some 0) (some 0) - midSlice1 c r (some 0) (some 1))) =
    (∑ c, ∑ r, a (.mid c r) *
      (midSlice1 c r (some 0) (some 0) - midSlice1 c r (some 0) (some 1))) *
    (∑ c, ∑ r, b (.mid c r) *
      (midSlice1 c r (some 0) (some 0) - midSlice1 c r (some 0) (some 1))) := sorry

lemma eps1Hom_one :
    (∑ c, ∑ r, asympOneG2 (.mid c r) *
      (midSlice1 c r (some 0) (some 0) - midSlice1 c r (some 0) (some 1))) = 1 := sorry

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
    (∑ c, ∑ r, a (.mid c r) * midSlice3 c r) * (∑ c, ∑ r, b (.mid c r) * midSlice3 c r) := sorry

lemma eps2Hom_one : (∑ c, ∑ r, asympOneG2 (.mid c r) * midSlice3 c r) = 1 := sorry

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
    (∑ c, ∑ r, a (.mid c r) • midSlice2 c r) * (∑ c, ∑ r, b (.mid c r) • midSlice2 c r) := sorry

lemma v2Hom_one : (∑ c, ∑ r, asympOneG2 (.mid c r) • midSlice2 c r) = 1 := sorry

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

abbrev NonSpecialEps1G2 : Type := PullbackModule eps1AlgHomG2 ℂ

abbrev NonSpecialV2G2 : Type := PullbackModule v2AlgHomG2 (Fin 2 → ℂ)

abbrev NonSpecialEps2G2 : Type := PullbackModule eps2AlgHomG2 ℂ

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
     ¬IsPositiveModule AsymptoticHeckeG2 asymptoticBasisSetG2 NonSpecialEps2G2) := sorry

end Arxiv251021499

end
