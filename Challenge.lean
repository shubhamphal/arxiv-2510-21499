/-
Copyright (c) 2026 Shubham Milind Phal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shubham Milind Phal, Gemini (Google DeepMind)
-/
module
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
@[expose] public section
set_option maxSynthPendingDepth 3
namespace Arxiv251021499
open scoped TensorProduct
@[instance 2000] theorem instNZ3 : NeZero 3 := Nat.instNeZeroSucc
@[instance 2000] theorem instNZ5 : NeZero 5 := Nat.instNeZeroSucc
structure ComplexRep (G : Type*) [Group G] where
  space : Type
  instAddCommGroup : AddCommGroup space
  instModule : Module ℂ space
  instFinite : Module.Finite ℂ space
  rho : G →* (space →ₗ[ℂ] space)
instance complexRepAddCommGroup {G : Type*} [Group G] (V : ComplexRep G) : AddCommGroup V.space := V.instAddCommGroup
instance complexRepModule {G : Type*} [Group G] (V : ComplexRep G) : Module ℂ V.space := V.instModule
instance complexRepFinite {G : Type*} [Group G] (V : ComplexRep G) : Module.Finite ℂ V.space := V.instFinite
def intertwinerSubmodule {G : Type*} [Group G] (V W : ComplexRep G) : Submodule ℂ (V.space →ₗ[ℂ] W.space) where
  carrier := {f | ∀ g : G, f.comp (V.rho g) = (W.rho g).comp f}
  zero_mem' g := (LinearMap.zero_comp (V.rho g)).trans (LinearMap.comp_zero (W.rho g)).symm
  add_mem' {f₁ f₂} h₁ h₂ g := (LinearMap.add_comp (V.rho g) f₂ f₁).trans ((congrArg₂ (· + ·) (h₁ g) (h₂ g)).trans (LinearMap.comp_add f₁ f₂ (W.rho g)).symm)
  smul_mem' c {f} hf g := (LinearMap.smul_comp c f (V.rho g)).trans ((congrArg (c • ·) (hf g)).trans (LinearMap.comp_smul (W.rho g) c f).symm)
structure ComplexRepEquiv {G : Type*} [Group G] (V W : ComplexRep G) where
  toLinearEquiv : V.space ≃ₗ[ℂ] W.space
  map_rho : ∀ (g : G) (v : V.space), toLinearEquiv (V.rho g v) = W.rho g (toLinearEquiv v)
def ComplexRepEquiv.refl {G : Type*} [Group G] (V : ComplexRep G) : ComplexRepEquiv V V where
  toLinearEquiv := LinearEquiv.refl ℂ V.space
  map_rho _ _ := rfl
def ComplexRepEquiv.symm {G : Type*} [Group G] {V W : ComplexRep G} (e : ComplexRepEquiv V W) : ComplexRepEquiv W V where
  toLinearEquiv := e.toLinearEquiv.symm
  map_rho g w := e.toLinearEquiv.injective ((e.toLinearEquiv.apply_symm_apply _).trans ((e.map_rho g (e.toLinearEquiv.symm w)).trans
          (congrArg (W.rho g) (e.toLinearEquiv.apply_symm_apply w))).symm)
def ComplexRepEquiv.trans {G : Type*} [Group G] {U V W : ComplexRep G} (e₁ : ComplexRepEquiv U V) (e₂ : ComplexRepEquiv V W) : ComplexRepEquiv U W where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_rho g u := (congrArg e₂.toLinearEquiv (e₁.map_rho g u)).trans (e₂.map_rho g _)
def ComplexRep.IsIrreducible {G : Type*} [Group G] (V : ComplexRep G) : Prop := Nontrivial V.space ∧ ∀ U : Submodule ℂ V.space, (∀ (g : G), ∀ u ∈ U, V.rho g u ∈ U) → U = ⊥ ∨ U = ⊤
noncomputable def ComplexRep.character {G : Type*} [Group G] (V : ComplexRep G) (g : G) : ℂ := LinearMap.trace ℂ V.space (V.rho g)
def ComplexRep.trivial (G : Type*) [Group G] : ComplexRep G where
  space := ℂ
  instAddCommGroup := inferInstance
  instModule := inferInstance
  instFinite := inferInstance
  rho :=
    { toFun := fun _ => LinearMap.id
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
def irredRepSetoid (G : Type*) [Group G] : Setoid {V : ComplexRep G // V.IsIrreducible} where
  r V W := Nonempty (ComplexRepEquiv V.1 W.1)
  iseqv :=
    { refl := fun V => ⟨ComplexRepEquiv.refl V.1⟩
      symm := fun ⟨e⟩ => ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩ }
def IrredRep (G : Type*) [Group G] := Quotient (irredRepSetoid G)
noncomputable def IrredRep.rep {G : Type*} [Group G] (ρ : IrredRep G) : ComplexRep G := (Quotient.out ρ).1
noncomputable def IrredRep.character {G : Type*} [Group G] (ρ : IrredRep G) (g : G) : ℂ := Quotient.liftOn ρ (fun V => V.1.character g) fun V₁ V₂ ⟨e⟩ =>
  (LinearMap.trace_conj' (V₁.1.rho g) e.toLinearEquiv).symm.trans (congrArg (LinearMap.trace ℂ V₂.1.space) (LinearMap.ext fun w => (e.map_rho g (e.toLinearEquiv.symm w)).trans
  (congrArg (V₂.1.rho g) (e.toLinearEquiv.apply_symm_apply w))))
noncomputable def IrredRep.degree {G : Type*} [Group G] (ρ : IrredRep G) : ℕ := Quotient.liftOn ρ (fun V => Module.finrank ℂ V.1.space) fun _ _ ⟨e⟩ => LinearEquiv.finrank_eq e.toLinearEquiv
noncomputable def IrredRep.multiplicity {G : Type*} [Group G] (ρ : IrredRep G) (W : ComplexRep G) : ℕ :=
  Quotient.liftOn ρ (fun V => Module.finrank ℂ ↥(intertwinerSubmodule V.1 W)) fun _ _ ⟨e⟩ => LinearEquiv.finrank_eq
      { toFun := fun f => ⟨f.1.comp e.toLinearEquiv.symm.toLinearMap, fun g => LinearMap.ext fun v₂ => (congrArg f.1 (e.symm.map_rho g v₂)).trans
                (LinearMap.congr_fun (f.2 g) (e.toLinearEquiv.symm v₂))⟩
        invFun := fun f => ⟨f.1.comp e.toLinearEquiv.toLinearMap, fun g => LinearMap.ext fun v₁ => (congrArg f.1 (e.map_rho g v₁)).trans (LinearMap.congr_fun (f.2 g) (e.toLinearEquiv v₁))⟩
        left_inv := fun f => Subtype.ext (LinearMap.ext fun v₁ => congrArg f.1 (e.toLinearEquiv.symm_apply_apply v₁))
        right_inv := fun f => Subtype.ext (LinearMap.ext fun v₂ => congrArg f.1 (e.toLinearEquiv.apply_symm_apply v₂))
        map_add' := fun _ _ => Subtype.ext rfl
        map_smul' := fun _ _ => Subtype.ext rfl }
theorem irredRep_first_orthogonality {G : Type*} [Group G] [Fintype G] [DecidableEq (IrredRep G)] (ρ σ : IrredRep G) : (Fintype.card G : ℂ)⁻¹ * ∑ g : G, σ.character g * ρ.character g⁻¹ =
  if ρ = σ then 1 else 0 := sorry
theorem irredRep_finite (G : Type*) [Group G] [Finite G] : Finite (IrredRep G) := sorry
noncomputable instance irredRepFintype (G : Type*) [Group G] [Finite G] : Fintype (IrredRep G) := @Fintype.ofFinite (IrredRep G) (irredRep_finite G)
def centralizerEndSubalgebra {G : Type*} [Group G] (U : ComplexRep G) : Subalgebra ℂ (Module.End ℂ U.space) where
  carrier := (intertwinerSubmodule U U : Set (U.space →ₗ[ℂ] U.space))
  zero_mem' := (intertwinerSubmodule U U).zero_mem
  add_mem' h₁ h₂ := (intertwinerSubmodule U U).add_mem h₁ h₂
  one_mem' g := (LinearMap.id_comp (U.rho g)).trans (LinearMap.comp_id (U.rho g)).symm
  mul_mem' {f₁ f₂} h₁ h₂ g := (LinearMap.comp_assoc (U.rho g) f₂ f₁).trans ((congrArg (f₁.comp ·) (h₂ g)).trans ((LinearMap.comp_assoc f₂ (U.rho g) f₁).symm.trans
          ((congrArg (·.comp f₂) (h₁ g)).trans (LinearMap.comp_assoc f₂ f₁ (U.rho g)))))
  algebraMap_mem' c g := (LinearMap.smul_comp c LinearMap.id (U.rho g)).trans ((congrArg (c • ·) ((LinearMap.id_comp (U.rho g)).trans (LinearMap.comp_id (U.rho g)).symm)).trans
          (LinearMap.comp_smul (U.rho g) c LinearMap.id).symm)
def postCompEndAlgHom {G : Type*} [Group G] (W U : ComplexRep G) : ↥(centralizerEndSubalgebra U) →ₐ[ℂ] Module.End ℂ ↥(intertwinerSubmodule W U) where
  toFun T :=
    { toFun := fun f => ⟨T.1.comp f.1, fun g => (LinearMap.comp_assoc (W.rho g) f.1 T.1).trans ((congrArg (T.1.comp ·) (f.2 g)).trans ((LinearMap.comp_assoc f.1 (U.rho g) T.1).symm.trans
                ((congrArg (·.comp f.1) (T.2 g)).trans (LinearMap.comp_assoc f.1 T.1 (U.rho g)))))⟩
      map_add' := fun f₁ f₂ => Subtype.ext (LinearMap.comp_add f₁.1 f₂.1 T.1)
      map_smul' := fun c f => Subtype.ext (LinearMap.comp_smul T.1 c f.1) }
  map_one' := LinearMap.ext fun _ => Subtype.ext rfl
  map_mul' _ _ := LinearMap.ext fun _ => Subtype.ext rfl
  map_zero' := LinearMap.ext fun _ => Subtype.ext rfl
  map_add' _ _ := LinearMap.ext fun _ => Subtype.ext rfl
  commutes' _ := LinearMap.ext fun _ => Subtype.ext rfl
structure EquivBundle (G X : Type*) [Group G] [MulAction G X] where
  fiber : X → Type
  instAddCommGroup : ∀ x : X, AddCommGroup (fiber x)
  instModule : ∀ x : X, Module ℂ (fiber x)
  instFinite : ∀ x : X, Module.Finite ℂ (fiber x)
  transport : ∀ (g : G) (x y : X), g • x = y → (fiber x →ₗ[ℂ] fiber y)
  transport_one : ∀ x : X, transport 1 x x (one_smul G x) = LinearMap.id
  transport_mul : ∀ (g₁ g₂ : G) (x y z : X) (h₂ : g₂ • x = y) (h₁ : g₁ • y = z), (transport g₁ y z h₁).comp (transport g₂ x y h₂) =
      transport (g₁ * g₂) x z ((mul_smul g₁ g₂ x).trans ((congrArg (g₁ • ·) h₂).trans h₁))
instance equivBundleFiberAddCommGroup {G X : Type*} [Group G] [MulAction G X] (V : EquivBundle G X) (x : X) : AddCommGroup (V.fiber x) := V.instAddCommGroup x
instance equivBundleFiberModule {G X : Type*} [Group G] [MulAction G X] (V : EquivBundle G X) (x : X) : Module ℂ (V.fiber x) := V.instModule x
instance equivBundleFiberFinite {G X : Type*} [Group G] [MulAction G X] (V : EquivBundle G X) (x : X) : Module.Finite ℂ (V.fiber x) := V.instFinite x
noncomputable def EquivBundle.fiberTrace {G X : Type*} [Group G] [MulAction G X] [DecidableEq X] (V : EquivBundle G X) (g : G) (x : X) : ℂ :=
  if h : g • x = x then LinearMap.trace ℂ (V.fiber x) (V.transport g x x h) else 0
structure EquivBundleHom {G X : Type*} [Group G] [MulAction G X] (V W : EquivBundle G X) where
  app : ∀ x : X, V.fiber x →ₗ[ℂ] W.fiber x
  comm : ∀ (g : G) (x y : X) (h : g • x = y), (app y).comp (V.transport g x y h) = (W.transport g x y h).comp (app x)
def bundleHomSubmodule {G X : Type*} [Group G] [MulAction G X] (V W : EquivBundle G X) : Submodule ℂ (∀ x : X, V.fiber x →ₗ[ℂ] W.fiber x) where
  carrier := {f | ∀ (g : G) (x y : X) (h : g • x = y), (f y).comp (V.transport g x y h) = (W.transport g x y h).comp (f x)}
  zero_mem' g x y h := (LinearMap.zero_comp (V.transport g x y h)).trans (LinearMap.comp_zero (W.transport g x y h)).symm
  add_mem' {f₁ f₂} h₁ h₂ g x y h := (LinearMap.add_comp (V.transport g x y h) (f₂ y) (f₁ y)).trans ((congrArg₂ (· + ·) (h₁ g x y h) (h₂ g x y h)).trans
        (LinearMap.comp_add (f₁ x) (f₂ x) (W.transport g x y h)).symm)
  smul_mem' c {f} hf g x y h := (LinearMap.smul_comp c (f y) (V.transport g x y h)).trans ((congrArg (c • ·) (hf g x y h)).trans (LinearMap.comp_smul (W.transport g x y h) c (f x)).symm)
structure EquivBundleEquiv {G X : Type*} [Group G] [MulAction G X] (V W : EquivBundle G X) where
  app : ∀ x : X, V.fiber x ≃ₗ[ℂ] W.fiber x
  comm : ∀ (g : G) (x y : X) (h : g • x = y) (v : V.fiber x), app y (V.transport g x y h v) = W.transport g x y h (app x v)
def EquivBundleEquiv.refl {G X : Type*} [Group G] [MulAction G X] (V : EquivBundle G X) : EquivBundleEquiv V V where
  app x := LinearEquiv.refl ℂ (V.fiber x)
  comm _ _ _ _ _ := rfl
def EquivBundleEquiv.symm {G X : Type*} [Group G] [MulAction G X] {V W : EquivBundle G X} (e : EquivBundleEquiv V W) : EquivBundleEquiv W V where
  app x := (e.app x).symm
  comm g x y h w := (e.app y).injective (((e.app y).apply_symm_apply _).trans ((e.comm g x y h ((e.app x).symm w)).trans
          (congrArg (W.transport g x y h) ((e.app x).apply_symm_apply w))).symm)
def EquivBundleEquiv.trans {G X : Type*} [Group G] [MulAction G X] {U V W : EquivBundle G X} (e₁ : EquivBundleEquiv U V) (e₂ : EquivBundleEquiv V W) : EquivBundleEquiv U W where
  app x := (e₁.app x).trans (e₂.app x)
  comm g x y h u := (congrArg (e₂.app y) (e₁.comm g x y h u)).trans (e₂.comm g x y h _)
def EquivBundle.IsSubbundle {G X : Type*} [Group G] [MulAction G X] (V : EquivBundle G X) (U : ∀ x : X, Submodule ℂ (V.fiber x)) : Prop :=
  ∀ (g : G) (x y : X) (h : g • x = y), ∀ u ∈ U x, V.transport g x y h u ∈ U y
def EquivBundle.IsIrreducible {G X : Type*} [Group G] [MulAction G X] (V : EquivBundle G X) : Prop := (∃ x : X, Nontrivial (V.fiber x)) ∧
  ∀ U : ∀ x : X, Submodule ℂ (V.fiber x), V.IsSubbundle U → (∀ x : X, U x = ⊥) ∨ (∀ x : X, U x = ⊤)
def EquivBundle.diagonal (G X : Type*) [Group G] [MulAction G X] : EquivBundle G (X × X) where
  fiber p := PLift (p.1 = p.2) → ℂ
  instAddCommGroup _ := inferInstance
  instModule _ := inferInstance
  instFinite _ := inferInstance
  transport g _ _ hpq :=
    { toFun := fun f hq => f ⟨MulAction.injective g ((Prod.mk.inj hpq).1.trans (hq.down.trans (Prod.mk.inj hpq).2.symm))⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  transport_one _ := LinearMap.ext fun _ => rfl
  transport_mul _ _ _ _ _ _ _ := LinearMap.ext fun _ => rfl
noncomputable def EquivBundle.conv {G : Type*} {X : Type} [Group G] [Fintype X] [MulAction G X] (V W : EquivBundle G (X × X)) : EquivBundle G (X × X) where
  fiber p := ∀ y : X, V.fiber (p.1, y) ⊗[ℂ] W.fiber (y, p.2)
  instAddCommGroup _ := inferInstance
  instModule _ := inferInstance
  instFinite _ := inferInstance
  transport g p q hpq :=
    { toFun := fun f y => TensorProduct.map (V.transport g (p.1, g⁻¹ • y) (q.1, y) (Prod.ext (Prod.mk.inj hpq).1 (smul_inv_smul g y))) (W.transport g (g⁻¹ • y, p.2) (y, q.2)
            (Prod.ext (smul_inv_smul g y) (Prod.mk.inj hpq).2))
          (f (g⁻¹ • y))
      map_add' := fun f₁ f₂ => funext fun y => map_add _ (f₁ (g⁻¹ • y)) (f₂ (g⁻¹ • y))
      map_smul' := fun c f => funext fun y => map_smul _ c (f (g⁻¹ • y)) }
  transport_one p := LinearMap.ext fun f => funext fun y =>
        let h1 : (1 : G)⁻¹ • y = y := (congrArg (· • y) inv_one).trans (one_smul G y)
        @Eq.ndrec X y (fun y' => ∀ hy' : (1 : G) • y' = y, TensorProduct.map (V.transport 1 (p.1, y') (p.1, y) (Prod.ext (one_smul G p.1) hy'))
              (W.transport 1 (y', p.2) (y, p.2) (Prod.ext hy' (one_smul G p.2)))
              (f y') = f y)
          (fun _ => congrFun (congrArg DFunLike.coe ((congrArg₂ TensorProduct.map (V.transport_one (p.1, y)) (W.transport_one (y, p.2))).trans TensorProduct.map_id)) (f y))
          ((1 : G)⁻¹ • y) h1.symm (smul_inv_smul (1 : G) y)
  transport_mul g₁ g₂ p q r h₂ h₁ := LinearMap.ext fun f => funext fun z =>
        let hmul : g₂⁻¹ • (g₁⁻¹ • z) = (g₁ * g₂)⁻¹ • z := (mul_smul g₂⁻¹ g₁⁻¹ z).symm.trans (congrArg (· • z) (mul_inv_rev g₁ g₂).symm)
        let hstep : TensorProduct.map (V.transport g₁ (q.1, g₁⁻¹ • z) (r.1, z) (Prod.ext (Prod.mk.inj h₁).1 (smul_inv_smul g₁ z))) (W.transport g₁ (g₁⁻¹ • z, q.2) (z, r.2)
                (Prod.ext (smul_inv_smul g₁ z) (Prod.mk.inj h₁).2))
              (TensorProduct.map (V.transport g₂ (p.1, g₂⁻¹ • (g₁⁻¹ • z)) (q.1, g₁⁻¹ • z) (Prod.ext (Prod.mk.inj h₂).1 (smul_inv_smul g₂ (g₁⁻¹ • z))))
                (W.transport g₂ (g₂⁻¹ • (g₁⁻¹ • z), p.2) (g₁⁻¹ • z, q.2) (Prod.ext (smul_inv_smul g₂ (g₁⁻¹ • z)) (Prod.mk.inj h₂).2))
                (f (g₂⁻¹ • (g₁⁻¹ • z)))) =
            TensorProduct.map (V.transport (g₁ * g₂) (p.1, g₂⁻¹ • (g₁⁻¹ • z)) (r.1, z) (Prod.ext ((mul_smul g₁ g₂ p.1).trans
                  ((congrArg (g₁ • ·) (Prod.mk.inj h₂).1).trans (Prod.mk.inj h₁).1))
                  ((mul_smul g₁ g₂ _).trans ((congrArg (g₁ • ·) (smul_inv_smul g₂ (g₁⁻¹ • z))).trans (smul_inv_smul g₁ z)))))
              (W.transport (g₁ * g₂) (g₂⁻¹ • (g₁⁻¹ • z), p.2) (z, r.2) (Prod.ext ((mul_smul g₁ g₂ _).trans ((congrArg (g₁ • ·) (smul_inv_smul g₂ (g₁⁻¹ • z))).trans (smul_inv_smul g₁ z)))
                  ((mul_smul g₁ g₂ p.2).trans ((congrArg (g₁ • ·) (Prod.mk.inj h₂).2).trans (Prod.mk.inj h₁).2))))
              (f (g₂⁻¹ • (g₁⁻¹ • z))) :=
          (LinearMap.congr_fun (TensorProduct.map_comp (V.transport g₁ (q.1, g₁⁻¹ • z) (r.1, z) (Prod.ext (Prod.mk.inj h₁).1 (smul_inv_smul g₁ z))) (W.transport g₁ (g₁⁻¹ • z, q.2) (z, r.2)
                (Prod.ext (smul_inv_smul g₁ z) (Prod.mk.inj h₁).2))
              (V.transport g₂ (p.1, g₂⁻¹ • (g₁⁻¹ • z)) (q.1, g₁⁻¹ • z) (Prod.ext (Prod.mk.inj h₂).1 (smul_inv_smul g₂ (g₁⁻¹ • z))))
              (W.transport g₂ (g₂⁻¹ • (g₁⁻¹ • z), p.2) (g₁⁻¹ • z, q.2) (Prod.ext (smul_inv_smul g₂ (g₁⁻¹ • z)) (Prod.mk.inj h₂).2))).symm
            (f (g₂⁻¹ • (g₁⁻¹ • z)))).trans
            (congrFun (congrArg DFunLike.coe (congrArg₂ TensorProduct.map (V.transport_mul g₁ g₂ (p.1, g₂⁻¹ • (g₁⁻¹ • z)) (q.1, g₁⁻¹ • z) (r.1, z)
                  (Prod.ext (Prod.mk.inj h₂).1 (smul_inv_smul g₂ (g₁⁻¹ • z)))
                  (Prod.ext (Prod.mk.inj h₁).1 (smul_inv_smul g₁ z)))
                (W.transport_mul g₁ g₂ (g₂⁻¹ • (g₁⁻¹ • z), p.2) (g₁⁻¹ • z, q.2) (z, r.2) (Prod.ext (smul_inv_smul g₂ (g₁⁻¹ • z)) (Prod.mk.inj h₂).2)
                  (Prod.ext (smul_inv_smul g₁ z) (Prod.mk.inj h₁).2))))
              (f (g₂⁻¹ • (g₁⁻¹ • z))))
        hstep.trans (@Eq.ndrec X ((g₁ * g₂)⁻¹ • z) (fun w => ∀ hw : (g₁ * g₂) • w = z, TensorProduct.map (V.transport (g₁ * g₂) (p.1, w) (r.1, z) (Prod.ext ((mul_smul g₁ g₂ p.1).trans
                    ((congrArg (g₁ • ·) (Prod.mk.inj h₂).1).trans (Prod.mk.inj h₁).1)) hw))
                (W.transport (g₁ * g₂) (w, p.2) (z, r.2) (Prod.ext hw ((mul_smul g₁ g₂ p.2).trans ((congrArg (g₁ • ·) (Prod.mk.inj h₂).2).trans (Prod.mk.inj h₁).2))))
                (f w) =
              TensorProduct.map (V.transport (g₁ * g₂) (p.1, (g₁ * g₂)⁻¹ • z) (r.1, z) (Prod.ext ((mul_smul g₁ g₂ p.1).trans
                    ((congrArg (g₁ • ·) (Prod.mk.inj h₂).1).trans (Prod.mk.inj h₁).1))
                    (smul_inv_smul (g₁ * g₂) z)))
                (W.transport (g₁ * g₂) ((g₁ * g₂)⁻¹ • z, p.2) (z, r.2) (Prod.ext (smul_inv_smul (g₁ * g₂) z) ((mul_smul g₁ g₂ p.2).trans
                      ((congrArg (g₁ • ·) (Prod.mk.inj h₂).2).trans (Prod.mk.inj h₁).2))))
                (f ((g₁ * g₂)⁻¹ • z)))
            (fun _ => rfl) (g₂⁻¹ • (g₁⁻¹ • z)) hmul.symm
            ((mul_smul g₁ g₂ _).trans ((congrArg (g₁ • ·) (smul_inv_smul g₂ (g₁⁻¹ • z))).trans (smul_inv_smul g₁ z))))
def IsNormalPair {G : Type*} [Group G] (H H' : Subgroup G) : Prop := H ≤ H' ∧ ∀ h ∈ H, ∀ g ∈ H', g * h * g⁻¹ ∈ H
def bundleSetoid (G X : Type*) [Group G] [MulAction G X] : Setoid (EquivBundle G X) where
  r V W := Nonempty (EquivBundleEquiv V W)
  iseqv :=
    { refl := fun V => ⟨EquivBundleEquiv.refl V⟩
      symm := fun ⟨e⟩ => ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩ }
def irredBundleSetoid (G X : Type*) [Group G] [MulAction G X] : Setoid {V : EquivBundle G X // V.IsIrreducible} where
  r V W := Nonempty (EquivBundleEquiv V.1 W.1)
  iseqv :=
    { refl := fun V => ⟨EquivBundleEquiv.refl V.1⟩
      symm := fun ⟨e⟩ => ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩ }
def IrredBundleClass (G X : Type*) [Group G] [MulAction G X] := Quotient (irredBundleSetoid G X)
structure BundleShortExact {G X : Type*} [Group G] [MulAction G X] (V U W : EquivBundle G X) : Prop where
  exists_exact : ∃ (i : EquivBundleHom V U) (p : EquivBundleHom U W), (∀ x : X, Function.Injective (i.app x)) ∧ (∀ x : X, Function.Surjective (p.app x)) ∧
      (∀ x : X, LinearMap.range (i.app x) = LinearMap.ker (p.app x))
def kgRelSubgroup (G X : Type*) [Group G] [MulAction G X] :
    AddSubgroup (FreeAbelianGroup (Quotient (bundleSetoid G X))) :=
  AddSubgroup.closure
    {r | ∃ V U W : EquivBundle G X, BundleShortExact V U W ∧ r = FreeAbelianGroup.of (Quotient.mk (bundleSetoid G X) U) - FreeAbelianGroup.of (Quotient.mk (bundleSetoid G X) V) -
        FreeAbelianGroup.of (Quotient.mk (bundleSetoid G X) W)}
def KGGroup (G X : Type*) [Group G] [MulAction G X] := FreeAbelianGroup (Quotient (bundleSetoid G X)) ⧸ kgRelSubgroup G X
instance kgGroupAddCommGroup (G X : Type*) [Group G] [MulAction G X] : AddCommGroup (KGGroup G X) := QuotientAddGroup.Quotient.addCommGroup (kgRelSubgroup G X)
def KGGroup.classOf {G X : Type*} [Group G] [MulAction G X] (V : EquivBundle G X) : KGGroup G X := QuotientAddGroup.mk (FreeAbelianGroup.of (Quotient.mk (bundleSetoid G X) V))
noncomputable def IrredBundleClass.multiplicity {G X : Type*} [Group G] [Fintype X] [MulAction G X] (b : IrredBundleClass G X) (V : EquivBundle G X) : ℕ :=
  Quotient.liftOn b (fun B => Module.finrank ℂ ↥(bundleHomSubmodule B.1 V)) fun _ _ ⟨e⟩ => LinearEquiv.finrank_eq
      { toFun := fun f => ⟨fun x => (f.1 x).comp (e.app x).symm.toLinearMap, fun g x y h => LinearMap.ext fun v₂ => (congrArg (f.1 y) (e.symm.comm g x y h v₂)).trans
                (LinearMap.congr_fun (f.2 g x y h) ((e.app x).symm v₂))⟩
        invFun := fun f => ⟨fun x => (f.1 x).comp (e.app x).toLinearMap, fun g x y h => LinearMap.ext fun v₁ => (congrArg (f.1 y) (e.comm g x y h v₁)).trans
                (LinearMap.congr_fun (f.2 g x y h) (e.app x v₁))⟩
        left_inv := fun f => Subtype.ext (funext fun x => LinearMap.ext fun v₁ => congrArg (f.1 x) ((e.app x).symm_apply_apply v₁))
        right_inv := fun f => Subtype.ext (funext fun x => LinearMap.ext fun v₂ => congrArg (f.1 x) ((e.app x).apply_symm_apply v₂))
        map_add' := fun _ _ => Subtype.ext rfl
        map_smul' := fun _ _ => Subtype.ext rfl }
noncomputable def IrredBundleClass.rep {G X : Type*} [Group G] [MulAction G X] (b : IrredBundleClass G X) : EquivBundle G X := (Quotient.out b).1
def indSubmodule {G : Type} {X : Type*} [Group G] [MulAction G X] (x₀ : X) (W : ComplexRep ↥(MulAction.stabilizer G x₀)) (x : X) : Submodule ℂ ({u : G // u • x₀ = x} → W.space) where
  carrier := {f | ∀ (u : {u : G // u • x₀ = x}) (s : ↥(MulAction.stabilizer G x₀)), f ⟨u.1 * s.1, (mul_smul u.1 s.1 x₀).trans ((congrArg (u.1 • ·) s.2).trans u.2)⟩ = W.rho s⁻¹ (f u)}
  zero_mem' _ _ := (map_zero _).symm
  add_mem' {f₁ f₂} h₁ h₂ u s := (congrArg₂ (· + ·) (h₁ u s) (h₂ u s)).trans (map_add (W.rho s⁻¹) (f₁ u) (f₂ u)).symm
  smul_mem' c {f} hf u s := (congrArg (c • ·) (hf u s)).trans (map_smul (W.rho s⁻¹) c (f u)).symm
lemma indSubmodule_finite {G : Type} {X : Type*} [Group G] [MulAction G X] (x₀ : X) (W : ComplexRep ↥(MulAction.stabilizer G x₀)) (x : X) : Module.Finite ℂ ↥(indSubmodule x₀ W x) := sorry
lemma indSubmodule_transport_mem {G : Type} {X : Type*} [Group G] [MulAction G X] (x₀ : X) (W : ComplexRep ↥(MulAction.stabilizer G x₀)) (g : G) (x y : X) (hxy : g • x = y)
  (f : ↥(indSubmodule x₀ W x)) : (fun u : {u : G // u • x₀ = y} => f.1 ⟨g⁻¹ * u.1, (mul_smul g⁻¹ u.1 x₀).trans ((congrArg (g⁻¹ • ·) u.2).trans
  (inv_smul_eq_iff.mpr hxy.symm))⟩) ∈ indSubmodule x₀ W y := sorry
def indBundle {G : Type} {X : Type*} [Group G] [MulAction G X] (x₀ : X) (W : ComplexRep ↥(MulAction.stabilizer G x₀)) : EquivBundle G X where
  fiber x := ↥(indSubmodule x₀ W x)
  instAddCommGroup _ := inferInstance
  instModule _ := inferInstance
  instFinite x := indSubmodule_finite x₀ W x
  transport g x y hxy :=
    { toFun := fun f => ⟨fun u => f.1 ⟨g⁻¹ * u.1, (mul_smul g⁻¹ u.1 x₀).trans ((congrArg (g⁻¹ • ·) u.2).trans (inv_smul_eq_iff.mpr hxy.symm))⟩, indSubmodule_transport_mem x₀ W g x y hxy f⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  transport_one _ := LinearMap.ext fun f => Subtype.ext (funext fun ⟨u, _⟩ => congrArg f.1 (Subtype.ext ((congrArg (· * u) inv_one).trans (one_mul u))))
  transport_mul g₁ g₂ _ _ _ _ _ := LinearMap.ext fun f => Subtype.ext (funext fun ⟨u, _⟩ => congrArg f.1 (Subtype.ext ((mul_assoc g₂⁻¹ g₁⁻¹ u).symm.trans
      (congrArg (· * u) (mul_inv_rev g₁ g₂).symm))))
theorem irredBundleClass_finite (G : Type) (X : Type*) [Group G] [Finite G] [Finite X] [MulAction G X] : Finite (IrredBundleClass G X) := sorry
noncomputable instance irredBundleClassFintype (G : Type) (X : Type*) [Group G] [Finite G] [Finite X] [MulAction G X] : Fintype (IrredBundleClass G X) :=
  @Fintype.ofFinite (IrredBundleClass G X) (irredBundleClass_finite G X)
def KGRing (G X : Type) [Group G] [Fintype G] [Fintype X] [MulAction G X] := KGGroup G (X × X)
noncomputable instance kgRingAddCommGroup (G X : Type) [Group G] [Fintype G] [Fintype X] [MulAction G X] : AddCommGroup (KGRing G X) := kgGroupAddCommGroup G (X × X)
theorem kgRing_laws (G X : Type) [Group G] [Fintype G] [Fintype X] [MulAction G X] : ∃ (mul : KGRing G X → KGRing G X → KGRing G X), (∀ V W : EquivBundle G (X × X),
  mul (KGGroup.classOf V) (KGGroup.classOf W) = KGGroup.classOf (V.conv W)) ∧ (∀ a b c, mul (mul a b) c = mul a (mul b c)) ∧ (∀ a, mul (KGGroup.classOf (EquivBundle.diagonal G X)) a = a) ∧
  (∀ a, mul a (KGGroup.classOf (EquivBundle.diagonal G X)) = a) ∧ (∀ a b c, mul a (b + c) = mul a b + mul a c) ∧ (∀ a b c, mul (a + b) c = mul a c + mul b c) ∧ (∀ a, mul 0 a = 0) ∧
  (∀ a, mul a 0 = 0) := sorry
noncomputable def KGRing.convMul {G X : Type} [Group G] [Fintype G] [Fintype X] [MulAction G X] (a b : KGRing G X) : KGRing G X := (Classical.indefiniteDescription _ (kgRing_laws G X)).1 a b
noncomputable instance kgRingRing (G X : Type) [Group G] [Fintype G] [Fintype X] [MulAction G X] : Ring (KGRing G X) :=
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
def KGRing.classOf {G X : Type} [Group G] [Fintype G] [Fintype X] [MulAction G X] (V : EquivBundle G (X × X)) : KGRing G X := KGGroup.classOf V
abbrev KGAlgebra (G X : Type) [Group G] [Fintype G] [Fintype X] [MulAction G X] := TensorProduct ℤ ℂ (KGRing G X)
noncomputable def KGAlgebra.classOf {G X : Type} [Group G] [Fintype G] [Fintype X] [MulAction G X] (V : EquivBundle G (X × X)) : KGAlgebra G X := (1 : ℂ) ⊗ₜ[ℤ] KGRing.classOf V
def canonicalBasisSet (G X : Type) [Group G] [Fintype G] [Fintype X] [MulAction G X] :
    Set (KGAlgebra G X) :=
  {t | ∃ V : EquivBundle G (X × X), V.IsIrreducible ∧ t = KGAlgebra.classOf V}
def IsPositiveModule (A : Type*) [Ring A] [Algebra ℂ A] (B : Set A) (M : Type*) [AddCommGroup M] [Module ℂ M] [Module A M] [IsScalarTower ℂ A M] : Prop :=
  ∃ (n : ℕ) (b : Module.Basis (Fin n) ℂ M), ∀ t ∈ B, ∀ i j : Fin n, ∃ r : ℝ, 0 ≤ r ∧ (b.repr (t • b j)) i = (r : ℂ)
def IsIntegrallyPositiveModule (A : Type*) [Ring A] [Algebra ℂ A] (B : Set A) (M : Type*) [AddCommGroup M] [Module ℂ M] [Module A M] [IsScalarTower ℂ A M] : Prop :=
  ∃ (n : ℕ) (b : Module.Basis (Fin n) ℂ M), ∀ t ∈ B, ∀ i j : Fin n, ∃ m : ℕ, (b.repr (t • b j)) i = (m : ℂ)
theorem IsIntegrallyPositiveModule.isPositiveModule {A : Type*} [Ring A] [Algebra ℂ A]
    {B : Set A} {M : Type*} [AddCommGroup M] [Module ℂ M] [Module A M] [IsScalarTower ℂ A M]
    (h : IsIntegrallyPositiveModule A B M) : IsPositiveModule A B M := sorry
noncomputable instance kgAlgebraComplex (G X : Type) [Group G] [Fintype G] [Fintype X] [MulAction G X] : Algebra ℂ (KGAlgebra G X) := inferInstance
def Centralizer (G : Type*) [Group G] (a : G) : Subgroup G := Subgroup.centralizer ({a} : Set G)
noncomputable instance centralizerFintype (G : Type*) [Group G] [Fintype G] (a : G) : Fintype ↥(Centralizer G a) := @Fintype.ofFinite ↥(Centralizer G a) inferInstance
abbrev FixedPt (X : Type*) {G : Type*} [Group G] [MulAction G X] (a : G) : Type _ :=
  {x : X // a • x = x}
noncomputable instance fixedPtFintype (X : Type*) {G : Type*} [Group G] [Fintype X] [MulAction G X] (a : G) : Fintype (FixedPt X a) :=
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
      map_one' := LinearMap.ext fun f => funext fun s => congrArg f ((congrArg (· • s) inv_one).trans (one_smul K s))
      map_mul' := fun k₁ k₂ => LinearMap.ext fun f => funext fun s => congrArg f ((congrArg (· • s) (mul_inv_rev k₁ k₂)).trans (mul_smul k₂⁻¹ k₁⁻¹ s)) }
noncomputable def fixedPermRep (G : Type*) (X : Type) [Group G] [Fintype X] [MulAction G X] (a : G) : ComplexRep ↥(Centralizer G a) := permRep ↥(Centralizer G a) (FixedPt X a)
theorem sliceAlgHom_exists (G X : Type) [Group G] [Fintype G] [Fintype X] [MulAction G X] [DecidableEq X] (a : G) :
  ∃ φ : KGAlgebra G X →ₐ[ℂ] ↥(centralizerEndSubalgebra (fixedPermRep G X a)), ∀ (V : EquivBundle G (X × X)) (f : FixedPt X a → ℂ) (x : FixedPt X a), (φ (KGAlgebra.classOf V)).1 f x =
  ∑ y : FixedPt X a, V.fiberTrace a (x.1, y.1) * f y := sorry
noncomputable def sliceAlgHom (G X : Type) [Group G] [Fintype G] [Fintype X] [MulAction G X] (a : G) : KGAlgebra G X →ₐ[ℂ] ↥(centralizerEndSubalgebra (fixedPermRep G X a)) :=
  let dec : DecidableEq X := Classical.decEq X
  (Classical.indefiniteDescription _ (@sliceAlgHom_exists G X _ _ _ _ dec a)).1
def conjSetoid (G : Type*) [Group G] : Setoid G where
  r a b := ∃ u : G, u * a * u⁻¹ = b
  iseqv :=
    { refl := fun a => ⟨1, (congrArg (· * (1 : G)⁻¹) (one_mul a)).trans ((congrArg (a * ·) inv_one).trans (mul_one a))⟩
      symm := fun {a _} ⟨u, hu⟩ => ⟨u⁻¹, (congrArg (fun t => u⁻¹ * t * u⁻¹⁻¹) hu.symm).trans ((congrArg (· * u⁻¹⁻¹) ((mul_assoc u⁻¹ (u * a) u⁻¹).symm.trans (congrArg (· * u⁻¹)
                ((mul_assoc u⁻¹ u a).symm.trans ((congrArg (· * a) (inv_mul_cancel u)).trans (one_mul a)))))).trans
            ((mul_assoc a u⁻¹ u⁻¹⁻¹).trans ((congrArg (a * ·) (mul_inv_cancel u⁻¹)).trans (mul_one a))))⟩
      trans := fun {a _ _} ⟨u, hu⟩ ⟨v, hv⟩ => ⟨v * u, (congrArg (· * (v * u)⁻¹) (mul_assoc v u a)).trans ((congrArg ((v * (u * a)) * ·) (mul_inv_rev v u)).trans
                ((mul_assoc (v * (u * a)) u⁻¹ v⁻¹).symm.trans ((congrArg (· * v⁻¹) ((mul_assoc v (u * a) u⁻¹).trans (congrArg (v * ·) hu))).trans hv)))⟩ }
def ConjClass (G : Type*) [Group G] := Quotient (conjSetoid G)
noncomputable instance conjClassFintype (G : Type*) [Group G] [Fintype G] : Fintype (ConjClass G) := @Quotient.fintype G _ (conjSetoid G) (fun _ _ => Classical.propDecidable _)
noncomputable def ConjClass.rep {G : Type*} [Group G] (c : ConjClass G) : G := Quotient.out c
abbrev LusztigPair (G : Type*) [Group G] := Σ c : ConjClass G, IrredRep ↥(Centralizer G c.rep)
noncomputable instance lusztigPairFintype (G : Type*) [Group G] [Fintype G] : Fintype (LusztigPair G) := Sigma.instFintype
noncomputable abbrev simpleKGModuleSpace (G X : Type) [Group G] [Fintype G] [Fintype X] [MulAction G X] (p : LusztigPair G) := ↥(intertwinerSubmodule p.2.rep (fixedPermRep G X p.1.rep))
noncomputable def simpleKGAlgHom (G X : Type) [Group G] [Fintype G] [Fintype X] [MulAction G X] (p : LusztigPair G) : KGAlgebra G X →ₐ[ℂ] Module.End ℂ (simpleKGModuleSpace G X p) :=
  (postCompEndAlgHom p.2.rep (fixedPermRep G X p.1.rep)).comp (sliceAlgHom G X p.1.rep)
def ActiveLusztigPair (G X : Type) [Group G] [Fintype G] [Fintype X] [MulAction G X] :=
  {p : LusztigPair G // Nontrivial (simpleKGModuleSpace G X p)}
noncomputable instance activeLusztigPairFintype (G X : Type) [Group G] [Fintype G] [Fintype X] [MulAction G X] : Fintype (ActiveLusztigPair G X) :=
  @Subtype.fintype (LusztigPair G) _ (fun _ => Classical.propDecidable _) inferInstance
noncomputable def artinWedderburnHom (G X : Type) [Group G] [Fintype G] [Fintype X] [MulAction G X] : KGAlgebra G X →ₐ[ℂ] ∀ p : LusztigPair G, Module.End ℂ (simpleKGModuleSpace G X p) :=
  AlgHom.pi (simpleKGAlgHom G X)
theorem artinWedderburnHom_bijective (G X : Type) [Group G] [Fintype G] [Fintype X] [MulAction G X] : Function.Bijective (artinWedderburnHom G X) := sorry
theorem simpleKGModule_isIrreducible (G X : Type) [Group G] [Fintype G] [Fintype X] [MulAction G X] (p : ActiveLusztigPair G X) : Nontrivial (simpleKGModuleSpace G X p.1) ∧
  ∀ U : Submodule ℂ (simpleKGModuleSpace G X p.1), (∀ t : KGAlgebra G X, ∀ u ∈ U, simpleKGAlgHom G X p.1 t u ∈ U) → U = ⊥ ∨ U = ⊤ := sorry
theorem trace_simpleKGModule_classOf {G X : Type} [Group G] [Fintype G] [Fintype X] [MulAction G X] [DecidableEq X] (p : LusztigPair G) (V : EquivBundle G (X × X)) :
  LinearMap.trace ℂ (simpleKGModuleSpace G X p) (simpleKGAlgHom G X p (KGAlgebra.classOf V)) = (Fintype.card ↥(Centralizer G p.1.rep) : ℂ)⁻¹ *
  ∑ z : ↥(Centralizer G p.1.rep), p.2.character z⁻¹ * ∑ x : FixedPt X p.1.rep, V.fiberTrace p.1.rep (x.1, z.1 • x.1) := sorry
def cosetFixedMap {G : Type} [Group G] {H H' : Subgroup G} (hle : H ≤ H') (a : G) (q : FixedPt (G ⧸ H) a) : FixedPt (G ⧸ H') a := ⟨Quotient.liftOn q.1 (fun u : G => (u : G ⧸ H'))
  (fun _ _ h => QuotientGroup.eq.mpr (hle (QuotientGroup.leftRel_apply.mp h))), Quotient.inductionOn q.1 (fun u (hu : ((a * u : G) : G ⧸ H) = (u : G ⧸ H)) =>
  QuotientGroup.eq.mpr (hle (QuotientGroup.eq.mp hu))) q.2⟩
def CosetFixedImage (G : Type) [Group G] (H H' : Subgroup G) (hpair : IsNormalPair H H') (a : G) : Type :=
  {q' : FixedPt (G ⧸ H') a // ∃ q : FixedPt (G ⧸ H) a, cosetFixedMap hpair.1 a q = q'}
noncomputable instance cosetFixedImageFintype (G : Type) [Group G] [Fintype G] (H H' : Subgroup G) (hpair : IsNormalPair H H') (a : G) :
    Fintype (CosetFixedImage G H H' hpair a) :=
  let finQ : Finite (G ⧸ H') := Finite.of_surjective (fun g : G => (g : G ⧸ H')) QuotientGroup.mk_surjective
  let finF : Finite (FixedPt (G ⧸ H') a) := @Subtype.finite (G ⧸ H') finQ _
  @Fintype.ofFinite (CosetFixedImage G H H' hpair a) (@Subtype.finite _ finF _)
instance cosetFixedImageAction (G : Type) [Group G] (H H' : Subgroup G) (hpair : IsNormalPair H H') (a : G) : MulAction ↥(Centralizer G a) (CosetFixedImage G H H' hpair a) where
  smul k r := ⟨k • r.1, Exists.elim r.2 fun q hq => ⟨k • q, (Subtype.ext (@Quotient.ind _ _ (fun x : G ⧸ H => Quotient.liftOn (k.1 • x) (fun u : G => (u : G ⧸ H'))
            (fun _ _ h => QuotientGroup.eq.mpr (hpair.1 (QuotientGroup.leftRel_apply.mp h))) =
          k.1 • Quotient.liftOn x (fun u : G => (u : G ⧸ H')) (fun _ _ h => QuotientGroup.eq.mpr (hpair.1 (QuotientGroup.leftRel_apply.mp h))))
        (fun _ => rfl) q.1)).trans (congrArg (k • ·) hq)⟩⟩
  one_smul r := Subtype.ext (one_smul _ r.1)
  mul_smul k₁ k₂ r := Subtype.ext (mul_smul k₁ k₂ r.1)
noncomputable def lusztigCosetImageRep (G : Type) [Group G] [Fintype G] (H H' : Subgroup G) (hpair : IsNormalPair H H') (a : G) : ComplexRep ↥(Centralizer G a) :=
  permRep ↥(Centralizer G a) (CosetFixedImage G H H' hpair a)
noncomputable def lusztigMultiplicity (G : Type) [Group G] [Fintype G] (H H' : Subgroup G) (hpair : IsNormalPair H H') (p : LusztigPair G) : ℕ :=
  p.2.multiplicity (lusztigCosetImageRep G H H' hpair p.1.rep)
def LusztigNewModule (G X : Type) [Group G] [Fintype G] [Fintype X] [MulAction G X] (H H' : Subgroup G) (hpair : IsNormalPair H H') : Type 1 :=
  ∀ p : LusztigPair G, Fin (lusztigMultiplicity G H H' hpair p) → simpleKGModuleSpace G X p
noncomputable instance lusztigNewModuleAddCommGroup (G X : Type) [Group G] [Fintype G] [Fintype X] [MulAction G X] (H H' : Subgroup G) (hpair : IsNormalPair H H') :
  AddCommGroup (LusztigNewModule G X H H' hpair) := @Pi.addCommGroup (LusztigPair G) (fun p => Fin (lusztigMultiplicity G H H' hpair p) → simpleKGModuleSpace G X p) fun _ => inferInstance
noncomputable instance lusztigNewModuleComplex (G X : Type) [Group G] [Fintype G] [Fintype X] [MulAction G X] (H H' : Subgroup G) (hpair : IsNormalPair H H') :
  Module ℂ (LusztigNewModule G X H H' hpair) := @Pi.module (LusztigPair G) (fun p => Fin (lusztigMultiplicity G H H' hpair p) → simpleKGModuleSpace G X p) ℂ _
  (fun _ => inferInstance) fun _ => inferInstance
noncomputable instance lusztigNewModuleFinite (G X : Type) [Group G] [Fintype G] [Fintype X] [MulAction G X] (H H' : Subgroup G) (hpair : IsNormalPair H H') :
  Module.Finite ℂ (LusztigNewModule G X H H' hpair) := inferInstanceAs (Module.Finite ℂ (∀ p : LusztigPair G, Fin (lusztigMultiplicity G H H' hpair p) → simpleKGModuleSpace G X p))
noncomputable instance lusztigNewModuleKG (G X : Type) [Group G] [Fintype G] [Fintype X] [MulAction G X] (H H' : Subgroup G) (hpair : IsNormalPair H H') :
    Module (KGAlgebra G X) (LusztigNewModule G X H H' hpair) where
  smul t f p i := simpleKGAlgHom G X p t (f p i)
  one_smul f := funext fun p => funext fun i => LinearMap.congr_fun (map_one (simpleKGAlgHom G X p)) (f p i)
  mul_smul t₁ t₂ f := funext fun p => funext fun i => LinearMap.congr_fun (map_mul (simpleKGAlgHom G X p) t₁ t₂) (f p i)
  smul_zero t := funext fun p => funext fun _ => map_zero (simpleKGAlgHom G X p t)
  smul_add t f₁ f₂ := funext fun p => funext fun i => map_add (simpleKGAlgHom G X p t) (f₁ p i) (f₂ p i)
  add_smul t₁ t₂ f := funext fun p => funext fun i => LinearMap.congr_fun (map_add (simpleKGAlgHom G X p) t₁ t₂) (f p i)
  zero_smul f := funext fun p => funext fun i => LinearMap.congr_fun (map_zero (simpleKGAlgHom G X p)) (f p i)
noncomputable instance lusztigNewModuleTower (G X : Type) [Group G] [Fintype G] [Fintype X] [MulAction G X] (H H' : Subgroup G) (hpair : IsNormalPair H H') :
  IsScalarTower ℂ (KGAlgebra G X) (LusztigNewModule G X H H' hpair) := ⟨fun c t f => funext fun p => funext fun i => LinearMap.congr_fun (map_smul (simpleKGAlgHom G X p) c t) (f p i)⟩
theorem finrank_lusztigNewModule (G X : Type) [Group G] [Fintype G] [Fintype X] [MulAction G X] (H H' : Subgroup G) (hpair : IsNormalPair H H') :
  Module.finrank ℂ (LusztigNewModule G X H H' hpair) = ∑ p : LusztigPair G, lusztigMultiplicity G H H' hpair p * Module.finrank ℂ (simpleKGModuleSpace G X p) := sorry
theorem lusztigNewModule_integrallyPositive (G X : Type) [Group G] [Fintype G] [Fintype X] [MulAction G X] (H H' : Subgroup G) (hpair : IsNormalPair H H') :
  IsIntegrallyPositiveModule (KGAlgebra G X) (canonicalBasisSet G X) (LusztigNewModule G X H H' hpair) := sorry
theorem lusztigNewModule_positive (G X : Type) [Group G] [Fintype G] [Fintype X] [MulAction G X] (H H' : Subgroup G) (hpair : IsNormalPair H H') :
  IsPositiveModule (KGAlgebra G X) (canonicalBasisSet G X) (LusztigNewModule G X H H' hpair) := sorry
theorem card_mul_finrank_lusztigNewModule (G X : Type) [Group G] [Fintype G] [Fintype X] [MulAction G X] [DecidableEq G] [DecidableEq X] (H H' : Subgroup G) [Fintype ↥H']
  [DecidablePred (· ∈ H)] [DecidablePred (· ∈ H')] (hpair : IsNormalPair H H') : Fintype.card ↥H' * Module.finrank ℂ (LusztigNewModule G X H H' hpair) =
  (Finset.univ.filter fun t : (G × G) × X => t.1.1 ∈ H ∧ t.1.2 ∈ H' ∧ t.1.1 * t.1.2 = t.1.2 * t.1.1 ∧ t.1.1 • t.2 = t.2 ∧ t.1.2 • t.2 = t.2).card := sorry
theorem isNormalPair_bot {G : Type*} [Group G] (H' : Subgroup G) : IsNormalPair (⊥ : Subgroup G) H' := sorry
theorem isNormalPair_self {G : Type*} [Group G] (H : Subgroup G) : IsNormalPair H H := sorry
theorem isNormalPair_top {G : Type*} [Group G] (N : Subgroup G) [hN : N.Normal] : IsNormalPair N (⊤ : Subgroup G) := sorry
theorem isNormalPair_of_le_comm {G : Type*} [CommGroup G] {M P : Subgroup G} (hMP : M ≤ P) : IsNormalPair M P := sorry
theorem special_pair_integrallyPositive (G X : Type) [Group G] [Fintype G] [Fintype X] [MulAction G X] : IsIntegrallyPositiveModule (KGAlgebra G X) (canonicalBasisSet G X)
      (LusztigNewModule G X ⊥ ⊤ (isNormalPair_bot ⊤)) ∧
    IsPositiveModule (KGAlgebra G X) (canonicalBasisSet G X) (LusztigNewModule G X ⊥ ⊤ (isNormalPair_bot ⊤)) ∧
    (∀ p : LusztigPair G,
      let cond := p.1.rep = 1 ∧ Nonempty (ComplexRepEquiv p.2.rep (ComplexRep.trivial ↥(Centralizer G p.1.rep)))
      (cond → lusztigMultiplicity G ⊥ ⊤ (isNormalPair_bot ⊤) p = 1) ∧
      (¬cond → lusztigMultiplicity G ⊥ ⊤ (isNormalPair_bot ⊤) p = 0)) := sorry
theorem constructible_pair_integrallyPositive (G X : Type) [Group G] [Fintype G] [Fintype X] [MulAction G X] (H : Subgroup G) :
  IsIntegrallyPositiveModule (KGAlgebra G X) (canonicalBasisSet G X) (LusztigNewModule G X H H (isNormalPair_self H)) ∧ IsPositiveModule (KGAlgebra G X) (canonicalBasisSet G X)
  (LusztigNewModule G X H H (isNormalPair_self H)) := sorry
theorem abelian_lusztigMultiplicity_and_positivity (G X : Type) [CommGroup G] [Fintype G] [Fintype X] [MulAction G X] [DecidableEq X]
    (M P : Subgroup G) [Fintype ↥P] [DecidablePred (· ∈ M)] [DecidablePred (· ∈ P)]
    (hMP : M ≤ P) :
    IsIntegrallyPositiveModule (KGAlgebra G X) (canonicalBasisSet G X) (LusztigNewModule G X M P (isNormalPair_of_le_comm hMP)) ∧
    IsPositiveModule (KGAlgebra G X) (canonicalBasisSet G X) (LusztigNewModule G X M P (isNormalPair_of_le_comm hMP)) ∧
    (∀ p : LusztigPair G,
      let cond := p.1.rep ∈ M ∧ ∀ z : ↥(Centralizer G p.1.rep), z.1 ∈ P → p.2.rep.rho z = LinearMap.id
      p.2.degree = 1 ∧
      (cond → lusztigMultiplicity G M P (isNormalPair_of_le_comm hMP) p = 1) ∧
      (¬cond → lusztigMultiplicity G M P (isNormalPair_of_le_comm hMP) p = 0)) ∧
    Fintype.card ↥P * Module.finrank ℂ (LusztigNewModule G X M P (isNormalPair_of_le_comm hMP)) = ∑ x : X, (Finset.univ.filter fun a : G => a ∈ M ∧ a • x = x).card *
        (Finset.univ.filter fun z : G => z ∈ P ∧ z • x = x).card := sorry
theorem elemAbelianTwo_lusztigNewModule_integrallyPositive (d : ℕ) (X : Type) [Fintype X] [MulAction (Fin d → Multiplicative (ZMod 2)) X]
  (M P : Subgroup (Fin d → Multiplicative (ZMod 2))) (hMP : M ≤ P) : IsIntegrallyPositiveModule (KGAlgebra (Fin d → Multiplicative (ZMod 2)) X)
  (canonicalBasisSet (Fin d → Multiplicative (ZMod 2)) X) (LusztigNewModule (Fin d → Multiplicative (ZMod 2)) X M P (isNormalPair_of_le_comm hMP)) ∧
  IsPositiveModule (KGAlgebra (Fin d → Multiplicative (ZMod 2)) X) (canonicalBasisSet (Fin d → Multiplicative (ZMod 2)) X)
  (LusztigNewModule (Fin d → Multiplicative (ZMod 2)) X M P (isNormalPair_of_le_comm hMP)) := sorry
def PullbackModule {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] (_φ : A →ₐ[ℂ] B) (M : Type*) := M
instance pullbackModuleAddCommGroup {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] (φ : A →ₐ[ℂ] B) (M : Type*) [AddCommGroup M] : AddCommGroup (PullbackModule φ M) :=
  ‹AddCommGroup M›
instance pullbackModuleComplex {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] (φ : A →ₐ[ℂ] B) (M : Type*) [AddCommGroup M] [Module ℂ M] : Module ℂ (PullbackModule φ M) :=
  ‹Module ℂ M›
instance pullbackModuleFinite {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] (φ : A →ₐ[ℂ] B) (M : Type*) [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M] :
  Module.Finite ℂ (PullbackModule φ M) := ‹Module.Finite ℂ M›
instance pullbackModuleAction {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] (φ : A →ₐ[ℂ] B) (M : Type*) [AddCommGroup M] [Module B M] : Module A (PullbackModule φ M) :=
  Module.compHom M φ.toRingHom
instance pullbackModuleTower {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] (φ : A →ₐ[ℂ] B) (M : Type*) [AddCommGroup M] [Module ℂ M] [Module B M]
  [IsScalarTower ℂ B M] : IsScalarTower ℂ A (PullbackModule φ M) := ⟨fun c a (m : M) => (congrArg (fun b : B => @HSMul.hSMul B M M instHSMul b m) (φ.map_smul_of_tower c a)).trans
  (smul_assoc c (φ a) m)⟩
theorem basedTransport_lusztigNewModule_integrallyPositive
    {J : Type*} [Ring J] [Algebra ℂ J] (BJ : Set J)
    (G X : Type) [Group G] [Fintype G] [Fintype X] [MulAction G X]
    (φ : J →ₐ[ℂ] KGAlgebra G X) (hφ : ∀ t ∈ BJ, φ t ∈ canonicalBasisSet G X)
    (H H' : Subgroup G) (hpair : IsNormalPair H H') :
    IsIntegrallyPositiveModule J BJ (PullbackModule φ (LusztigNewModule G X H H' hpair)) := sorry
theorem basedTransport_lusztigNewModule_positive
    {J : Type*} [Ring J] [Algebra ℂ J] (BJ : Set J)
    (G X : Type) [Group G] [Fintype G] [Fintype X] [MulAction G X]
    (φ : J →ₐ[ℂ] KGAlgebra G X) (hφ : ∀ t ∈ BJ, φ t ∈ canonicalBasisSet G X)
    (H H' : Subgroup G) (hpair : IsNormalPair H H') :
    IsPositiveModule J BJ (PullbackModule φ (LusztigNewModule G X H H' hpair)) := sorry
theorem trace_nonneg_of_isPositiveModule {A : Type*} [Ring A] [Algebra ℂ A] {B : Set A}
    {M : Type*} [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M] [Module A M]
    [IsScalarTower ℂ A M] (hpos : IsPositiveModule A B M) {t : A} (ht : t ∈ B) :
    ∃ r : ℝ, 0 ≤ r ∧ LinearMap.trace ℂ M (DistribSMul.toLinearMap ℂ M t) = (r : ℂ) := sorry
def fixElem {n : ℕ} (k : Fin n) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {σ | σ k = k}
  one_mem' := rfl
  mul_mem' {σ _} hσ hτ := (congrArg σ hτ).trans hσ
  inv_mem' {σ} hσ := (congrArg σ.symm hσ).symm.trans (σ.symm_apply_apply k)
def blockStab {n : ℕ} (p : Fin n → Bool) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {σ | ∀ i : Fin n, p (σ i) = p i}
  one_mem' _ := rfl
  mul_mem' {_ τ} hσ hτ i := (hσ (τ i)).trans (hτ i)
  inv_mem' {σ} hσ i := (hσ (σ.symm i)).symm.trans (congrArg p (σ.apply_symm_apply i))
def s3H21 : Subgroup (Equiv.Perm (Fin 3)) := fixElem 0
def s4Tau : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2
def s4H31 : Subgroup (Equiv.Perm (Fin 4)) := fixElem 3
def s4H22 : Subgroup (Equiv.Perm (Fin 4)) := blockStab fun i => (i == 0) || (i == 3)
def s4H211 : Subgroup (Equiv.Perm (Fin 4)) := fixElem 1 ⊓ fixElem 2
def s4H4Tilde : Subgroup (Equiv.Perm (Fin 4)) := Centralizer (Equiv.Perm (Fin 4)) s4Tau
def s5Tau : Equiv.Perm (Fin 5) := Equiv.swap 0 3 * Equiv.swap 1 2
def s5H41 : Subgroup (Equiv.Perm (Fin 5)) := fixElem 4
def s5H32 : Subgroup (Equiv.Perm (Fin 5)) := blockStab fun i => (i == 0) || (i == 1) || (i == 2)
def s5H311 : Subgroup (Equiv.Perm (Fin 5)) := fixElem 3 ⊓ fixElem 4
def s5H2111a : Subgroup (Equiv.Perm (Fin 5)) := fixElem 0 ⊓ (fixElem 1 ⊓ fixElem 2)
def s5H221 : Subgroup (Equiv.Perm (Fin 5)) := fixElem 4 ⊓ blockStab fun i => (i == 0) || (i == 3)
def s5H2111b : Subgroup (Equiv.Perm (Fin 5)) := fixElem 1 ⊓ (fixElem 2 ⊓ fixElem 4)
def s5H5Tilde : Subgroup (Equiv.Perm (Fin 5)) := fixElem 4 ⊓ Centralizer (Equiv.Perm (Fin 5)) s5Tau
inductive ExceptionalFamily : Type
  | c1_S1 : ExceptionalFamily
  | c2_S2 : ExceptionalFamily
  | c3_S2 : ExceptionalFamily
  | c4_S3_G2 : ExceptionalFamily
  | c5_S3_E : ExceptionalFamily
  | c11_S4_F4 : ExceptionalFamily
  | c17_S5_E8 : ExceptionalFamily
def ExceptionalFamily.deg : ExceptionalFamily → ℕ
  | .c1_S1 => 1 | .c2_S2 => 2 | .c3_S2 => 2 | .c4_S3_G2 => 3 | .c5_S3_E => 3 | .c11_S4_F4 => 4 | .c17_S5_E8 => 5
def ExceptionalFamily.thetaList : (F : ExceptionalFamily) → List (Subgroup (Equiv.Perm (Fin F.deg)) × Subgroup (Equiv.Perm (Fin F.deg)))
  | .c1_S1 => [(⊥, ⊤)] | .c2_S2 => [(⊥, ⊤), (⊤, ⊤)] | .c3_S2 => [(⊥, ⊤), (⊤, ⊤), (⊥, ⊥)] | .c4_S3_G2 => [(⊥, ⊤), (⊥, s3H21), (s3H21, s3H21), (⊤, ⊤)]
  | .c5_S3_E => [(⊥, ⊤), (⊥, s3H21), (s3H21, s3H21), (⊤, ⊤), (⊥, ⊥)] | .c11_S4_F4 => [(⊥, ⊤), (⊥, s4H31), (⊥, s4H22), (⊥, s4H211), (s4H211, s4H22), (s4H22, s4H4Tilde),
  (s4H211, s4H211), (s4H31, s4H31), (⊤, ⊤), (s4H22, s4H22), (s4H4Tilde, s4H4Tilde)]
  | .c17_S5_E8 => [(⊥, ⊤), (⊥, s5H41), (⊥, s5H32), (⊥, s5H311), (⊥, s5H221), (⊥, s5H2111a), (s5H2111a, s5H32), (s5H2111b, s5H221), (s5H311, s5H32), (s5H221, s5H5Tilde),
  (s5H221, s5H221), (s5H32, s5H32), (s5H2111a, s5H2111a), (s5H311, s5H311), (s5H41, s5H41), (⊤, ⊤), (s5H5Tilde, s5H5Tilde)]
theorem exceptionalTheta_total_count : ([ExceptionalFamily.c1_S1, .c2_S2, .c3_S2, .c4_S3_G2, .c5_S3_E, .c11_S4_F4, .c17_S5_E8].map fun F => F.thetaList.length) = [1, 2, 3, 4, 5, 11, 17] ∧
  ([ExceptionalFamily.c1_S1, .c2_S2, .c3_S2, .c4_S3_G2, .c5_S3_E, .c11_S4_F4, .c17_S5_E8].map fun F => F.thetaList.length).sum = 43 := sorry
theorem exceptionalTheta_all_isNormalPair (F : ExceptionalFamily) (p : Subgroup (Equiv.Perm (Fin F.deg)) × Subgroup (Equiv.Perm (Fin F.deg)))
  (hp : p ∈ F.thetaList) : IsNormalPair p.1 p.2 := sorry
theorem exceptionalTheta_all_integrallyPositive (F : ExceptionalFamily) (X : Type) [Fintype X] [MulAction (Equiv.Perm (Fin F.deg)) X]
  (p : Subgroup (Equiv.Perm (Fin F.deg)) × Subgroup (Equiv.Perm (Fin F.deg))) (hp : p ∈ F.thetaList) : IsIntegrallyPositiveModule (KGAlgebra (Equiv.Perm (Fin F.deg)) X)
  (canonicalBasisSet (Equiv.Perm (Fin F.deg)) X) (LusztigNewModule (Equiv.Perm (Fin F.deg)) X p.1 p.2 (exceptionalTheta_all_isNormalPair F p hp)) ∧
  IsPositiveModule (KGAlgebra (Equiv.Perm (Fin F.deg)) X) (canonicalBasisSet (Equiv.Perm (Fin F.deg)) X) (LusztigNewModule (Equiv.Perm (Fin F.deg)) X p.1 p.2
  (exceptionalTheta_all_isNormalPair F p hp)) := sorry
theorem e8_h32_quot_h2111_equiv_sym3 : IsNormalPair s5H2111a s5H32 ∧ ∃ φ : ↥s5H32 →* Equiv.Perm (Fin 3), Function.Surjective φ ∧ (∀ g : ↥s5H32, g ∈ φ.ker ↔ g.1 ∈ s5H2111a) ∧
  ∃ a b : Equiv.Perm (Fin 3), a * b ≠ b * a := sorry
theorem alternating_pair_integrallyPositive (n : ℕ) (X : Type) [Fintype X] [MulAction (Equiv.Perm (Fin n)) X] : IsIntegrallyPositiveModule (KGAlgebra (Equiv.Perm (Fin n)) X)
  (canonicalBasisSet (Equiv.Perm (Fin n)) X) (LusztigNewModule (Equiv.Perm (Fin n)) X Equiv.Perm.sign.ker ⊤ (isNormalPair_top Equiv.Perm.sign.ker)) ∧
  IsPositiveModule (KGAlgebra (Equiv.Perm (Fin n)) X) (canonicalBasisSet (Equiv.Perm (Fin n)) X) (LusztigNewModule (Equiv.Perm (Fin n)) X Equiv.Perm.sign.ker ⊤
  (isNormalPair_top Equiv.Perm.sign.ker)) := sorry
inductive WeylG2 : Type
  | one : WeylG2
  | mid : Bool → Fin 5 → WeylG2
  | w0 : WeylG2
  deriving DecidableEq
def weylG2ToDihedral : WeylG2 → Fin 6 × Bool
  | .one => (0, false) | .mid false 0 => (0, true) | .mid false 1 => (5, false) | .mid false 2 => (5, true) | .mid false 3 => (4, false) | .mid false 4 => (4, true)
  | .mid true 0 => (1, true) | .mid true 1 => (1, false) | .mid true 2 => (2, true) | .mid true 3 => (2, false) | .mid true 4 => (3, true) | .w0 => (3, false)
def dihedralToWeylG2 : Fin 6 × Bool → WeylG2
  | (0, false) => .one | (0, true) => .mid false 0 | (5, false) => .mid false 1 | (5, true) => .mid false 2 | (4, false) => .mid false 3 | (4, true) => .mid false 4
  | (1, true) => .mid true 0 | (1, false) => .mid true 1 | (2, true) => .mid true 2 | (2, false) => .mid true 3 | (3, true) => .mid true 4 | (3, false) => .w0
lemma weylG2_left_inv (w : WeylG2) : dihedralToWeylG2 (weylG2ToDihedral w) = w := sorry
lemma weylG2_right_inv (p : Fin 6 × Bool) : weylG2ToDihedral (dihedralToWeylG2 p) = p := sorry
instance instFintypeWeylG2 : Fintype WeylG2 := Fintype.ofEquiv (Fin 6 × Bool) ⟨dihedralToWeylG2, weylG2ToDihedral, weylG2_right_inv, weylG2_left_inv⟩
def dihMul (p q : Fin 6 × Bool) : Fin 6 × Bool :=
  match p.2 with | false => (p.1 + q.1, q.2) | true => (p.1 - q.1, !q.2)
def dihInv (p : Fin 6 × Bool) : Fin 6 × Bool :=
  match p.2 with | false => (-p.1, false) | true => (p.1, true)
lemma weylG2_mul_assoc (a b c : WeylG2) : dihedralToWeylG2 (dihMul (weylG2ToDihedral (dihedralToWeylG2 (dihMul (weylG2ToDihedral a) (weylG2ToDihedral b)))) (weylG2ToDihedral c)) =
  dihedralToWeylG2 (dihMul (weylG2ToDihedral a) (weylG2ToDihedral (dihedralToWeylG2 (dihMul (weylG2ToDihedral b) (weylG2ToDihedral c))))) := sorry
lemma weylG2_one_mul (a : WeylG2) : dihedralToWeylG2 (dihMul (weylG2ToDihedral .one) (weylG2ToDihedral a)) = a := sorry
lemma weylG2_mul_one (a : WeylG2) : dihedralToWeylG2 (dihMul (weylG2ToDihedral a) (weylG2ToDihedral .one)) = a := sorry
lemma weylG2_inv_mul (a : WeylG2) : dihedralToWeylG2 (dihMul (weylG2ToDihedral (dihedralToWeylG2 (dihInv (weylG2ToDihedral a)))) (weylG2ToDihedral a)) = .one := sorry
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
  | .one => 0 | .mid _ k => k.1 + 1 | .w0 => 6
theorem weylG2_coxeter_relations : Fintype.card WeylG2 = 12 ∧ sGenG2 false * sGenG2 false = 1 ∧ sGenG2 true * sGenG2 true = 1 ∧ (sGenG2 false * sGenG2 true) ^ 3 = .w0 ∧
  (sGenG2 true * sGenG2 false) ^ 3 = .w0 := sorry
abbrev LaurentZ : Type := ℤ →₀ ℤ
noncomputable def vPow (n : ℤ) : LaurentZ := Finsupp.single n 1
noncomputable def laurentMul (p q : LaurentZ) : LaurentZ := p.sum fun a c => q.sum fun b d => Finsupp.single (a + b) (c * d)
noncomputable def barLaurent (p : LaurentZ) : LaurentZ := p.sum fun a c => Finsupp.single (-a) c
def evalOneLaurent (p : LaurentZ) : ℤ := p.sum fun _ c => c
lemma laurentMul_zero_l (q : LaurentZ) : laurentMul 0 q = 0 := sorry
lemma laurentMul_zero_r (p : LaurentZ) : laurentMul p 0 = 0 := sorry
lemma laurentMul_add_l (p₁ p₂ q : LaurentZ) : laurentMul (p₁ + p₂) q = laurentMul p₁ q + laurentMul p₂ q := sorry
lemma laurentMul_add_r (p q₁ q₂ : LaurentZ) : laurentMul p (q₁ + q₂) = laurentMul p q₁ + laurentMul p q₂ := sorry
lemma laurentMul_comm (p q : LaurentZ) : laurentMul p q = laurentMul q p := sorry
lemma laurentMul_assoc (p q r : LaurentZ) : laurentMul (laurentMul p q) r = laurentMul p (laurentMul q r) := sorry
lemma laurentMul_one_l (p : LaurentZ) : laurentMul (vPow 0) p = p := sorry
noncomputable instance instCommRingLaurentZ : CommRing LaurentZ :=
  { (inferInstance : AddCommGroup LaurentZ) with
    mul := laurentMul, one := vPow 0, zero_mul := laurentMul_zero_l, mul_zero := laurentMul_zero_r,
    left_distrib := laurentMul_add_r, right_distrib := laurentMul_add_l,
    mul_assoc := laurentMul_assoc, mul_comm := laurentMul_comm, one_mul := laurentMul_one_l,
    mul_one := fun p => (laurentMul_comm p (vPow 0)).trans (laurentMul_one_l p) }
def HeckeG2 : Type := WeylG2 → LaurentZ
noncomputable instance instAddCommGroupHeckeG2 : AddCommGroup HeckeG2 := inferInstanceAs (AddCommGroup (WeylG2 → LaurentZ))
noncomputable instance instModuleLaurentHeckeG2 : Module LaurentZ HeckeG2 := inferInstanceAs (Module LaurentZ (WeylG2 → LaurentZ))
noncomputable def stdHeckeG2 (w : WeylG2) : HeckeG2 := fun y => if y = w then 1 else 0
lemma heckeGenLeft_add (b : Bool) (f g : HeckeG2) : (fun y => (f + g) (sGenG2 b * y) + if lengthG2 (sGenG2 b * y) < lengthG2 y then (vPow 1 - vPow (-1)) * (f + g) y else 0) =
  (fun y => f (sGenG2 b * y) + if lengthG2 (sGenG2 b * y) < lengthG2 y then (vPow 1 - vPow (-1)) * f y else 0) + (fun y => g (sGenG2 b * y) + if lengthG2 (sGenG2 b * y) < lengthG2 y then
  (vPow 1 - vPow (-1)) * g y else 0) := sorry
lemma heckeGenLeft_smul (b : Bool) (r : LaurentZ) (f : HeckeG2) : (fun y => (r • f) (sGenG2 b * y) + if lengthG2 (sGenG2 b * y) < lengthG2 y then (vPow 1 - vPow (-1)) * (r • f) y else 0) =
  r • (fun y => f (sGenG2 b * y) + if lengthG2 (sGenG2 b * y) < lengthG2 y then (vPow 1 - vPow (-1)) * f y else 0) := sorry
noncomputable def heckeGenLeft (b : Bool) : HeckeG2 →ₗ[LaurentZ] HeckeG2 where
  toFun f y := f (sGenG2 b * y) + if lengthG2 (sGenG2 b * y) < lengthG2 y then (vPow 1 - vPow (-1)) * f y else 0
  map_add' := heckeGenLeft_add b
  map_smul' := heckeGenLeft_smul b
noncomputable def heckeAltLeft : Bool → ℕ → (HeckeG2 →ₗ[LaurentZ] HeckeG2)
  | _, 0 => LinearMap.id | b, n + 1 => (heckeGenLeft b).comp (heckeAltLeft (!b) n)
noncomputable def heckeWordLeft : WeylG2 → (HeckeG2 →ₗ[LaurentZ] HeckeG2)
  | .one => LinearMap.id | .mid b k => heckeAltLeft b (k.1 + 1) | .w0 => heckeAltLeft false 6
noncomputable def heckeEndOf (f : HeckeG2) : HeckeG2 →ₗ[LaurentZ] HeckeG2 := ∑ w : WeylG2, f w • heckeWordLeft w
lemma heckeEndOf_apply_one (f : HeckeG2) : heckeEndOf f (stdHeckeG2 .one) = f := sorry
lemma hecke_mul_assoc (f g h : HeckeG2) : heckeEndOf (heckeEndOf f g) h = heckeEndOf f (heckeEndOf g h) := sorry
lemma hecke_one_mul (f : HeckeG2) : heckeEndOf (stdHeckeG2 .one) f = f := sorry
lemma hecke_add_mul (f₁ f₂ g : HeckeG2) : heckeEndOf (f₁ + f₂) g = heckeEndOf f₁ g + heckeEndOf f₂ g := sorry
lemma hecke_zero_mul (g : HeckeG2) : heckeEndOf 0 g = 0 := sorry
noncomputable instance instRingHeckeG2 : Ring HeckeG2 :=
  { instAddCommGroupHeckeG2 with
    mul := fun f g => heckeEndOf f g, one := stdHeckeG2 .one, one_mul := hecke_one_mul,
    mul_one := heckeEndOf_apply_one, mul_assoc := hecke_mul_assoc,
    left_distrib := fun f g₁ g₂ => map_add (heckeEndOf f) g₁ g₂, right_distrib := hecke_add_mul,
    zero_mul := hecke_zero_mul, mul_zero := fun f => map_zero (heckeEndOf f) }
theorem heckeG2_quadratic_and_braid : (∀ b : Bool, (stdHeckeG2 (sGenG2 b) - vPow 1 • (1 : HeckeG2)) * (stdHeckeG2 (sGenG2 b) + vPow (-1) • (1 : HeckeG2)) = 0) ∧
  (stdHeckeG2 (sGenG2 false) * stdHeckeG2 (sGenG2 true)) ^ 3 = stdHeckeG2 .w0 ∧ (stdHeckeG2 (sGenG2 true) * stdHeckeG2 (sGenG2 false)) ^ 3 = stdHeckeG2 .w0 := sorry
noncomputable def klBasisG2 (w : WeylG2) : HeckeG2 := fun y => if y = w ∨ lengthG2 y < lengthG2 w then vPow ((lengthG2 y : ℤ) - (lengthG2 w : ℤ)) else 0
noncomputable def barAltG2 : Bool → ℕ → HeckeG2
  | _, 0 => stdHeckeG2 .one | b, n + 1 => heckeGenLeft b (barAltG2 (!b) n) - (vPow 1 - vPow (-1)) • barAltG2 (!b) n
noncomputable def barHeckeG2 (f : HeckeG2) : HeckeG2 := ∑ w : WeylG2, barLaurent (f w) •
    match w with
    | .one => stdHeckeG2 .one
    | .mid b k => barAltG2 b (k.1 + 1)
    | .w0 => barAltG2 false 6
theorem klBasisG2_bar_and_degree (w : WeylG2) : barHeckeG2 (klBasisG2 w) = klBasisG2 w ∧ klBasisG2 w w = 1 ∧
  (∀ (y : WeylG2) (n : ℤ), y ≠ w → klBasisG2 w y n ≠ 0 → lengthG2 y < lengthG2 w ∧ n < 0) := sorry
def aFnG2 : WeylG2 → ℕ
  | .one => 0 | .mid _ _ => 1 | .w0 => 6
def endGenG2 (b : Bool) (k : Fin 5) : Bool := if k.1 % 2 = 0 then b else !b
def verlindeG2 (k q r : Fin 5) : Bool := (k.1 ≤ q.1 + r.1) && (q.1 ≤ k.1 + r.1) && (r.1 ≤ k.1 + q.1) && (k.1 + q.1 + r.1 ≤ 8) && ((k.1 + q.1 + r.1) % 2 == 0)
def gammaG2 : WeylG2 → WeylG2 → WeylG2 → ℕ
  | .one, .one, .one => 1 | .w0, .w0, .w0 => 1 | .mid b k, .mid j q, .mid c r => if c = b ∧ j = endGenG2 b k ∧ verlindeG2 k q r = true then 1 else 0 | _, _, _ => 0
theorem heckeG2_kl_aFn_and_gamma : (∀ x y : WeylG2, ∃! h : WeylG2 → LaurentZ, klBasisG2 x * klBasisG2 y = ∑ z : WeylG2, h z • klBasisG2 z) ∧ (∀ (x y : WeylG2) (h : WeylG2 → LaurentZ),
  klBasisG2 x * klBasisG2 y = ∑ z : WeylG2, h z • klBasisG2 z → ∀ z : WeylG2, (∀ n : ℤ, h z n ≠ 0 → n ≤ (aFnG2 z : ℤ)) ∧ h z (aFnG2 z : ℤ) = (gammaG2 x y z : ℤ)) ∧
  (∀ z : WeylG2, ∃ x y : WeylG2, gammaG2 x y z ≠ 0) ∧ (∀ d : WeylG2, klBasisG2 d .one (-(aFnG2 d : ℤ)) ≠ 0 ↔ d = .one ∨ d = sGenG2 false ∨ d = sGenG2 true ∨ d = .w0) := sorry
def AsymptoticHeckeG2 : Type := WeylG2 → ℂ
noncomputable instance instAddCommGroupAsympG2 : AddCommGroup AsymptoticHeckeG2 := inferInstanceAs (AddCommGroup (WeylG2 → ℂ))
noncomputable instance instModuleComplexAsympG2 : Module ℂ AsymptoticHeckeG2 := inferInstanceAs (Module ℂ (WeylG2 → ℂ))
instance instFiniteAsympG2 : Module.Finite ℂ AsymptoticHeckeG2 := inferInstanceAs (Module.Finite ℂ (WeylG2 → ℂ))
def tBasisG2 (w : WeylG2) : AsymptoticHeckeG2 := fun z => if z = w then 1 else 0
def asymptoticBasisSetG2 : Set AsymptoticHeckeG2 := Set.range tBasisG2
noncomputable def asympMulG2 (a b : AsymptoticHeckeG2) : AsymptoticHeckeG2 := fun z => ∑ x : WeylG2, ∑ y : WeylG2, a x * b y * (gammaG2 x y z : ℂ)
def asympOneG2 : AsymptoticHeckeG2
  | .one => 1 | .mid _ 0 => 1 | .w0 => 1 | _ => 0
def midSlice1 : Bool → Fin 5 → Matrix (Option (Fin 3)) (Option (Fin 3)) ℂ
  | false, 0 => fun x y => if x = none ∧ y = none then 1 else 0 | false, 1 => fun x y => if x = none ∧ y ≠ none then 1 else 0 | false, 2 => fun x y => if x = none ∧ y = none then 2 else 0
  | false, 3 => fun x y => if x = none ∧ y ≠ none then 1 else 0 | false, 4 => fun x y => if x = none ∧ y = none then 1 else 0 | true, 0 => fun x y => if x ≠ none ∧ x = y then 1 else 0
  | true, 1 => fun x y => if x ≠ none ∧ y = none then 1 else 0 | true, 2 => fun x y => if x ≠ none ∧ y ≠ none ∧ x ≠ y then 1 else 0
  | true, 3 => fun x y => if x ≠ none ∧ y = none then 1 else 0 | true, 4 => fun x y => if x ≠ none ∧ x = y then 1 else 0
def midSlice2 : Bool → Fin 5 → Matrix (Fin 2) (Fin 2) ℂ
  | false, 0 => fun i j => if i = 0 ∧ j = 0 then 1 else 0 | false, 1 => fun i j => if i = 0 ∧ j = 1 then 1 else 0 | false, 2 => 0 | false, 3 => fun i j => if i = 0 ∧ j = 1 then -1 else 0
  | false, 4 => fun i j => if i = 0 ∧ j = 0 then -1 else 0 | true, 0 => fun i j => if i = 1 ∧ j = 1 then 1 else 0 | true, 1 => fun i j => if i = 1 ∧ j = 0 then 1 else 0 | true, 2 => 0
  | true, 3 => fun i j => if i = 1 ∧ j = 0 then -1 else 0 | true, 4 => fun i j => if i = 1 ∧ j = 1 then -1 else 0
def midSlice3 : Bool → Fin 5 → ℂ
  | false, 0 => 1 | false, 2 => -1 | false, 4 => 1 | _, _ => 0
lemma asympG2_assoc (a b c : AsymptoticHeckeG2) : asympMulG2 (asympMulG2 a b) c = asympMulG2 a (asympMulG2 b c) := sorry
lemma asympG2_one_mul (a : AsymptoticHeckeG2) : asympMulG2 asympOneG2 a = a := sorry
lemma asympG2_mul_one (a : AsymptoticHeckeG2) : asympMulG2 a asympOneG2 = a := sorry
lemma asympG2_add_r (a b c : AsymptoticHeckeG2) : asympMulG2 a (b + c) = asympMulG2 a b + asympMulG2 a c := sorry
lemma asympG2_add_l (a b c : AsymptoticHeckeG2) : asympMulG2 (a + b) c = asympMulG2 a c + asympMulG2 b c := sorry
lemma asympG2_zero_l (a : AsymptoticHeckeG2) : asympMulG2 0 a = 0 := sorry
lemma asympG2_zero_r (a : AsymptoticHeckeG2) : asympMulG2 a 0 = 0 := sorry
noncomputable instance instRingAsympG2 : Ring AsymptoticHeckeG2 :=
  { instAddCommGroupAsympG2 with
    mul := asympMulG2, one := asympOneG2, mul_assoc := asympG2_assoc,
    one_mul := asympG2_one_mul, mul_one := asympG2_mul_one, left_distrib := asympG2_add_r,
    right_distrib := asympG2_add_l, zero_mul := asympG2_zero_l, mul_zero := asympG2_zero_r }
lemma asympG2_smul_l (c : ℂ) (a b : AsymptoticHeckeG2) : c • asympMulG2 a b = asympMulG2 (c • a) b := sorry
lemma asympG2_smul_r (c : ℂ) (a b : AsymptoticHeckeG2) : c • asympMulG2 a b = asympMulG2 a (c • b) := sorry
noncomputable instance instAlgebraAsympG2 : Algebra ℂ AsymptoticHeckeG2 := Algebra.ofModule (fun c a b => (asympG2_smul_l c a b).symm) (fun c a b => (asympG2_smul_r c a b).symm)
theorem tBasisG2_mul_and_one : (∀ x y : WeylG2, tBasisG2 x * tBasisG2 y = ∑ z, (gammaG2 x y z : ℂ) • tBasisG2 z) ∧ (1 : AsymptoticHeckeG2) =
  tBasisG2 .one + tBasisG2 (sGenG2 false) + tBasisG2 (sGenG2 true) + tBasisG2 .w0 := sorry
instance instMulActionSym3Option : MulAction (Equiv.Perm (Fin 3)) (Option (Fin 3)) where
  smul σ x := x.map σ
  one_smul x := Option.casesOn x rfl fun _ => rfl
  mul_smul _ _ x := Option.casesOn x rfl fun _ => rfl
lemma cellZeroProj_mul (a b : AsymptoticHeckeG2) : asympMulG2 a b .one = a .one * b .one := sorry
lemma cellTopProj_mul (a b : AsymptoticHeckeG2) : asympMulG2 a b .w0 = a .w0 * b .w0 := sorry
noncomputable def cellZeroAlgHomG2 : @AlgHom ℂ AsymptoticHeckeG2 ℂ _ instRingAsympG2.toSemiring _ instAlgebraAsympG2 _ where
  toFun a := a .one
  map_one' := rfl
  map_mul' := cellZeroProj_mul
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' := mul_one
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
lemma s3StdAct_one : s3StdAct 1 = LinearMap.id := sorry
lemma s3StdAct_mul (σ τ : Equiv.Perm (Fin 3)) : s3StdAct (σ * τ) = (s3StdAct σ).comp (s3StdAct τ) := sorry
noncomputable def s3StdRep (K : Subgroup (Equiv.Perm (Fin 3))) :
    @ComplexRep ↥K (Subgroup.toGroup K) :=
  @ComplexRep.mk ↥K (Subgroup.toGroup K) (Fin 2 → ℂ)
    (@Pi.addCommGroup (Fin 2) (fun _ => ℂ) (fun _ => Complex.addCommGroup)) (@Pi.module (Fin 2) (fun _ => ℂ) ℂ Complex.commRing.toSemiring (fun _ => Complex.addCommGroup.toAddCommMonoid) (fun _ => @Semiring.toModule ℂ Complex.commRing.toSemiring)) (@Module.Finite.pi ℂ Complex.commRing.toSemiring (Fin 2) (fun _ => ℂ) _ (fun _ => Complex.addCommGroup.toAddCommMonoid) (fun _ => @Semiring.toModule ℂ Complex.commRing.toSemiring) (fun _ => @Module.Finite.self ℂ Complex.commRing.toSemiring))
    (@MonoidHom.mk ↥K ((Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) (Subgroup.toGroup K).toMulOneClass.toMulOne (@Module.End.instMonoid ℂ (Fin 2 → ℂ) Complex.commRing.toSemiring (@Pi.addCommGroup (Fin 2) (fun _ => ℂ) (fun _ => Complex.addCommGroup)).toAddCommMonoid (@Pi.module (Fin 2) (fun _ => ℂ) ℂ Complex.commRing.toSemiring (fun _ => Complex.addCommGroup.toAddCommMonoid) (fun _ => @Semiring.toModule ℂ Complex.commRing.toSemiring))).toMulOneClass.toMulOne
      (@OneHom.mk ↥K ((Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) (Subgroup.toGroup K).toOne (@Module.End.instMonoid ℂ (Fin 2 → ℂ) Complex.commRing.toSemiring (@Pi.addCommGroup (Fin 2) (fun _ => ℂ) (fun _ => Complex.addCommGroup)).toAddCommMonoid (@Pi.module (Fin 2) (fun _ => ℂ) ℂ Complex.commRing.toSemiring (fun _ => Complex.addCommGroup.toAddCommMonoid) (fun _ => @Semiring.toModule ℂ Complex.commRing.toSemiring))).toOne (fun g => s3StdAct g.1) s3StdAct_one) (fun g₁ g₂ => s3StdAct_mul g₁.1 g₂.1))
noncomputable def g2IrredBundle : Bool → Fin 5 → EquivBundle (Equiv.Perm (Fin 3)) (Option (Fin 3) × Option (Fin 3))
  | false, 0 => indBundle (G := Equiv.Perm (Fin 3)) (none, none) (ComplexRep.trivial _) | false, 1 => indBundle (G := Equiv.Perm (Fin 3)) (none, some 0) (ComplexRep.trivial _)
  | false, 2 => indBundle (G := Equiv.Perm (Fin 3)) (none, none) (s3StdRep _) | false, 3 => indBundle (G := Equiv.Perm (Fin 3)) (none, some 0) (s3SignRep _)
  | false, 4 => indBundle (G := Equiv.Perm (Fin 3)) (none, none) (s3SignRep _) | true, 0 => indBundle (G := Equiv.Perm (Fin 3)) (some 0, some 0) (ComplexRep.trivial _)
  | true, 1 => indBundle (G := Equiv.Perm (Fin 3)) (some 0, none) (ComplexRep.trivial _) | true, 2 => indBundle (G := Equiv.Perm (Fin 3)) (some 0, some 1) (ComplexRep.trivial _)
  | true, 3 => indBundle (G := Equiv.Perm (Fin 3)) (some 0, none) (s3SignRep _) | true, 4 => indBundle (G := Equiv.Perm (Fin 3)) (some 0, some 0) (s3SignRep _)
lemma g2MidMap_mul (f g : AsymptoticHeckeG2) : (∑ c, ∑ r, asympMulG2 f g (.mid c r) • KGAlgebra.classOf (g2IrredBundle c r)) =
  (∑ b₁, ∑ k₁, f (.mid b₁ k₁) • KGAlgebra.classOf (g2IrredBundle b₁ k₁)) * (∑ b₂, ∑ k₂, g (.mid b₂ k₂) • KGAlgebra.classOf (g2IrredBundle b₂ k₂)) := sorry
lemma g2MidMap_one : (∑ c, ∑ r, asympOneG2 (.mid c r) • KGAlgebra.classOf (g2IrredBundle c r)) = (1 : KGAlgebra (Equiv.Perm (Fin 3)) (Option (Fin 3))) := sorry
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
theorem asymptoticHeckeG2_equiv_KGAlgebra : Function.Bijective (fun a : AsymptoticHeckeG2 => (cellZeroAlgHomG2 a, cellMidAlgHomG2 a, cellTopAlgHomG2 a)) ∧ (∀ (b : Bool) (k : Fin 5),
  cellMidAlgHomG2 (tBasisG2 (.mid b k)) ∈ canonicalBasisSet (Equiv.Perm (Fin 3)) (Option (Fin 3))) ∧ cellMidAlgHomG2 '' {tBasisG2 (.mid b k) | (b : Bool) (k : Fin 5)} =
  canonicalBasisSet (Equiv.Perm (Fin 3)) (Option (Fin 3)) ∧ cellMidAlgHomG2 (tBasisG2 .one) = 0 ∧ cellMidAlgHomG2 (tBasisG2 .w0) = 0 := sorry
noncomputable def psiGenG2 (b : Bool) : AsymptoticHeckeG2 := -tBasisG2 .one + tBasisG2 (.mid b 0) - tBasisG2 (.mid (!b) 0) + tBasisG2 (.mid b 1) + tBasisG2 .w0
noncomputable def psiAltG2 : Bool → ℕ → AsymptoticHeckeG2
  | _, 0 => 1 | b, n + 1 => psiGenG2 b * psiAltG2 (!b) n
noncomputable def lusztigPsiOnGroupG2 : WeylG2 → AsymptoticHeckeG2
  | .one => 1 | .mid b k => psiAltG2 b (k.1 + 1) | .w0 => psiAltG2 false 6
def GroupAlgebraG2 : Type := WeylG2 → ℂ
noncomputable instance instAddCommGroupGroupAlgG2 : AddCommGroup GroupAlgebraG2 := inferInstanceAs (AddCommGroup (WeylG2 → ℂ))
noncomputable instance instModuleComplexGroupAlgG2 : Module ℂ GroupAlgebraG2 := inferInstanceAs (Module ℂ (WeylG2 → ℂ))
instance instFiniteGroupAlgG2 : Module.Finite ℂ GroupAlgebraG2 := inferInstanceAs (Module.Finite ℂ (WeylG2 → ℂ))
noncomputable def grpMulG2 (f g : GroupAlgebraG2) : GroupAlgebraG2 := fun w => ∑ u : WeylG2, f u * g (u⁻¹ * w)
def grpOneG2 : GroupAlgebraG2 := fun w => if w = 1 then 1 else 0
lemma grpMulG2_assoc (f g h : GroupAlgebraG2) : grpMulG2 (grpMulG2 f g) h = grpMulG2 f (grpMulG2 g h) := sorry
lemma grpMulG2_one_l (f : GroupAlgebraG2) : grpMulG2 grpOneG2 f = f := sorry
lemma grpMulG2_one_r (f : GroupAlgebraG2) : grpMulG2 f grpOneG2 = f := sorry
lemma grpMulG2_add_l (f₁ f₂ g : GroupAlgebraG2) : grpMulG2 (f₁ + f₂) g = grpMulG2 f₁ g + grpMulG2 f₂ g := sorry
lemma grpMulG2_add_r (f g₁ g₂ : GroupAlgebraG2) : grpMulG2 f (g₁ + g₂) = grpMulG2 f g₁ + grpMulG2 f g₂ := sorry
lemma grpMulG2_zero_l (g : GroupAlgebraG2) : grpMulG2 0 g = 0 := sorry
lemma grpMulG2_zero_r (f : GroupAlgebraG2) : grpMulG2 f 0 = 0 := sorry
noncomputable instance instRingGroupAlgG2 : Ring GroupAlgebraG2 :=
  { instAddCommGroupGroupAlgG2 with
    mul := grpMulG2, one := grpOneG2, mul_assoc := grpMulG2_assoc,
    one_mul := grpMulG2_one_l, mul_one := grpMulG2_one_r, left_distrib := grpMulG2_add_r,
    right_distrib := grpMulG2_add_l, zero_mul := grpMulG2_zero_l, mul_zero := grpMulG2_zero_r }
lemma grpAlgG2_smul_l (c : ℂ) (f g : GroupAlgebraG2) : c • grpMulG2 f g = grpMulG2 (c • f) g := sorry
lemma grpAlgG2_smul_r (c : ℂ) (f g : GroupAlgebraG2) : c • grpMulG2 f g = grpMulG2 f (c • g) := sorry
noncomputable instance instAlgebraGroupAlgG2 : Algebra ℂ GroupAlgebraG2 := Algebra.ofModule (fun c a b => (grpAlgG2_smul_l c a b).symm) (fun c a b => (grpAlgG2_smul_r c a b).symm)
def ofWeylG2 (w : WeylG2) : GroupAlgebraG2 := fun u => if u = w then 1 else 0
lemma lusztigPsiG2_mul (f g : GroupAlgebraG2) : (∑ w, grpMulG2 f g w • lusztigPsiOnGroupG2 w) = (∑ u, f u • lusztigPsiOnGroupG2 u) * (∑ v, g v • lusztigPsiOnGroupG2 v) := sorry
lemma lusztigPsiG2_one : (∑ w, grpOneG2 w • lusztigPsiOnGroupG2 w) = (1 : AsymptoticHeckeG2) := sorry
lemma lusztigPsiG2_comm (c : ℂ) : (∑ w, (algebraMap ℂ GroupAlgebraG2 c) w • lusztigPsiOnGroupG2 w) = algebraMap ℂ AsymptoticHeckeG2 c := sorry
noncomputable def lusztigPsiG2 : GroupAlgebraG2 →ₐ[ℂ] AsymptoticHeckeG2 where
  toFun f := ∑ w : WeylG2, f w • lusztigPsiOnGroupG2 w
  map_one' := lusztigPsiG2_one
  map_mul' := lusztigPsiG2_mul
  map_zero' := Finset.sum_eq_zero fun _ _ => zero_smul _ _
  map_add' f g := (Finset.sum_congr rfl fun w _ => add_smul (f w) (g w) _).trans Finset.sum_add_distrib
  commutes' := lusztigPsiG2_comm
theorem lusztigPsiG2_spec : (∀ u : WeylG2, lusztigPsiG2 (ofWeylG2 u) = lusztigPsiOnGroupG2 u) ∧ (∀ u v : WeylG2, ofWeylG2 (u * v) = ofWeylG2 u * ofWeylG2 v) ∧
  (∀ b : Bool, ∀ hs : WeylG2 → WeylG2 → LaurentZ, (∀ d, klBasisG2 (sGenG2 b) * klBasisG2 d = ∑ z, hs d z • klBasisG2 z) → lusztigPsiG2 (ofWeylG2 (sGenG2 b)) =
  ∑ z, ((∑ d ∈ ({.one, sGenG2 false, sGenG2 true, .w0} : Finset WeylG2), if aFnG2 z = aFnG2 d then evalOneLaurent (hs d z) - (if z = d then 1 else 0) else 0 : ℤ) : ℂ) • tBasisG2 z) := sorry
abbrev NewRepG2_c0 : Type := PullbackModule cellZeroAlgHomG2 ℂ
abbrev NewRepG2_c6 : Type := PullbackModule cellTopAlgHomG2 ℂ
abbrev NewRepG2_mid (H H' : Subgroup (Equiv.Perm (Fin 3))) (hpair : IsNormalPair H H') : Type 1 := PullbackModule cellMidAlgHomG2
  (LusztigNewModule (Equiv.Perm (Fin 3)) (Option (Fin 3)) H H' hpair)
theorem weylG2_all_newReps_integrallyPositive : IsIntegrallyPositiveModule AsymptoticHeckeG2 asymptoticBasisSetG2 NewRepG2_c0 ∧
  IsPositiveModule AsymptoticHeckeG2 asymptoticBasisSetG2 NewRepG2_c0 ∧ IsIntegrallyPositiveModule AsymptoticHeckeG2 asymptoticBasisSetG2 NewRepG2_c6 ∧
  IsPositiveModule AsymptoticHeckeG2 asymptoticBasisSetG2 NewRepG2_c6 ∧ (∀ (H H' : Subgroup (Equiv.Perm (Fin 3))) (hpair : IsNormalPair H H'),
  IsIntegrallyPositiveModule AsymptoticHeckeG2 asymptoticBasisSetG2 (NewRepG2_mid H H' hpair) ∧ IsPositiveModule AsymptoticHeckeG2 asymptoticBasisSetG2 (NewRepG2_mid H H' hpair)) ∧
  Module.finrank ℂ (NewRepG2_mid ⊥ ⊤ (isNormalPair_bot ⊤)) = 2 ∧ Module.finrank ℂ (NewRepG2_mid ⊥ s3H21 (isNormalPair_bot s3H21)) = 3 ∧
  Module.finrank ℂ (NewRepG2_mid s3H21 s3H21 (isNormalPair_self s3H21)) = 5 ∧ Module.finrank ℂ (NewRepG2_mid ⊤ ⊤ (isNormalPair_self ⊤)) = 5 := sorry
lemma eps1Hom_mul (a b : AsymptoticHeckeG2) : (∑ c, ∑ r, asympMulG2 a b (.mid c r) * (midSlice1 c r (some 0) (some 0) - midSlice1 c r (some 0) (some 1))) = (∑ c, ∑ r, a (.mid c r) *
  (midSlice1 c r (some 0) (some 0) - midSlice1 c r (some 0) (some 1))) * (∑ c, ∑ r, b (.mid c r) * (midSlice1 c r (some 0) (some 0) - midSlice1 c r (some 0) (some 1))) := sorry
lemma eps1Hom_one : (∑ c, ∑ r, asympOneG2 (.mid c r) * (midSlice1 c r (some 0) (some 0) - midSlice1 c r (some 0) (some 1))) = 1 := sorry
noncomputable def eps1AlgHomG2 : AsymptoticHeckeG2 →ₐ[ℂ] ℂ where
  toFun a := ∑ c, ∑ r, a (.mid c r) * (midSlice1 c r (some 0) (some 0) - midSlice1 c r (some 0) (some 1))
  map_one' := eps1Hom_one
  map_mul' := eps1Hom_mul
  map_zero' := Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => zero_mul _
  map_add' a b := (Finset.sum_congr rfl fun c _ => (Finset.sum_congr rfl fun r _ => add_mul (a (.mid c r)) (b (.mid c r)) _).trans Finset.sum_add_distrib).trans Finset.sum_add_distrib
  commutes' c := (Finset.sum_congr rfl fun i _ => (Finset.sum_congr rfl fun r _ => mul_assoc c (asympOneG2 (.mid i r)) _).trans (Finset.mul_sum _ _ c).symm).trans
      ((Finset.mul_sum _ _ c).symm.trans ((congrArg (c * ·) eps1Hom_one).trans (mul_one c)))
lemma eps2Hom_mul (a b : AsymptoticHeckeG2) : (∑ c, ∑ r, asympMulG2 a b (.mid c r) * midSlice3 c r) =
  (∑ c, ∑ r, a (.mid c r) * midSlice3 c r) * (∑ c, ∑ r, b (.mid c r) * midSlice3 c r) := sorry
lemma eps2Hom_one : (∑ c, ∑ r, asympOneG2 (.mid c r) * midSlice3 c r) = 1 := sorry
noncomputable def eps2AlgHomG2 : AsymptoticHeckeG2 →ₐ[ℂ] ℂ where
  toFun a := ∑ c, ∑ r, a (.mid c r) * midSlice3 c r
  map_one' := eps2Hom_one
  map_mul' := eps2Hom_mul
  map_zero' := Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => zero_mul _
  map_add' a b := (Finset.sum_congr rfl fun c _ => (Finset.sum_congr rfl fun r _ => add_mul (a (.mid c r)) (b (.mid c r)) _).trans Finset.sum_add_distrib).trans Finset.sum_add_distrib
  commutes' c := (Finset.sum_congr rfl fun i _ => (Finset.sum_congr rfl fun r _ => mul_assoc c (asympOneG2 (.mid i r)) _).trans (Finset.mul_sum _ _ c).symm).trans
      ((Finset.mul_sum _ _ c).symm.trans ((congrArg (c * ·) eps2Hom_one).trans (mul_one c)))
lemma v2Hom_mul (a b : AsymptoticHeckeG2) : (∑ c, ∑ r, asympMulG2 a b (.mid c r) • midSlice2 c r) =
  (∑ c, ∑ r, a (.mid c r) • midSlice2 c r) * (∑ c, ∑ r, b (.mid c r) • midSlice2 c r) := sorry
lemma v2Hom_one : (∑ c, ∑ r, asympOneG2 (.mid c r) • midSlice2 c r) = 1 := sorry
noncomputable def v2AlgHomG2 : AsymptoticHeckeG2 →ₐ[ℂ] Module.End ℂ (Fin 2 → ℂ) where
  toFun a := Matrix.toLin' (∑ c, ∑ r, a (.mid c r) • midSlice2 c r)
  map_one' := (congrArg Matrix.toLin' v2Hom_one).trans Matrix.toLin'_one
  map_mul' a b := (congrArg Matrix.toLin' (v2Hom_mul a b)).trans (Matrix.toLin'_mul _ _)
  map_zero' := (congrArg Matrix.toLin' (Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => zero_smul ℂ _)).trans (map_zero _)
  map_add' a b := (congrArg Matrix.toLin' ((Finset.sum_congr rfl fun c _ => (Finset.sum_congr rfl fun r _ => add_smul (a (.mid c r)) (b (.mid c r)) _).trans
        Finset.sum_add_distrib).trans Finset.sum_add_distrib)).trans (map_add _ _ _)
  commutes' c := (congrArg Matrix.toLin' ((Finset.sum_congr rfl fun i _ => (Finset.sum_congr rfl fun r _ => mul_smul c (asympOneG2 (.mid i r)) _).trans Finset.smul_sum.symm).trans
      (Finset.smul_sum.symm.trans (congrArg (c • ·) v2Hom_one)))).trans
    ((map_smul Matrix.toLin' c 1).trans ((congrArg (c • ·) Matrix.toLin'_one).trans (Algebra.algebraMap_eq_smul_one c).symm))
abbrev NonSpecialEps1G2 : Type := PullbackModule eps1AlgHomG2 ℂ
abbrev NonSpecialV2G2 : Type := PullbackModule v2AlgHomG2 (Fin 2 → ℂ)
abbrev NonSpecialEps2G2 : Type := PullbackModule eps2AlgHomG2 ℂ
theorem weylG2_nonSpecial_irred_not_positive : Function.Bijective lusztigPsiG2 ∧ (eps1AlgHomG2 (lusztigPsiG2 (ofWeylG2 (sGenG2 false))) = -1 ∧
  eps1AlgHomG2 (lusztigPsiG2 (ofWeylG2 (sGenG2 true))) = 1 ∧ ¬IsPositiveModule AsymptoticHeckeG2 asymptoticBasisSetG2 NonSpecialEps1G2) ∧ (LinearMap.trace ℂ (Fin 2 → ℂ)
  (v2AlgHomG2 (lusztigPsiG2 (ofWeylG2 (sGenG2 false * sGenG2 true)))) = -1 ∧ LinearMap.trace ℂ (Fin 2 → ℂ) (v2AlgHomG2 (lusztigPsiG2 (ofWeylG2 .w0))) = 2 ∧
  ¬IsPositiveModule AsymptoticHeckeG2 asymptoticBasisSetG2 NonSpecialV2G2) ∧ (eps2AlgHomG2 (lusztigPsiG2 (ofWeylG2 (sGenG2 false))) = 1 ∧
  eps2AlgHomG2 (lusztigPsiG2 (ofWeylG2 (sGenG2 true))) = -1 ∧ ¬IsPositiveModule AsymptoticHeckeG2 asymptoticBasisSetG2 NonSpecialEps2G2) := sorry
end Arxiv251021499
end
