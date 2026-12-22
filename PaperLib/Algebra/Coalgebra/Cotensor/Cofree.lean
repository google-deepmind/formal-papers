module

public import PaperLib.Algebra.Coalgebra.Cotensor.Coalgebra
public import PaperLib.Algebra.HopfAlgebra.BiGalois
public import Mathlib.RingTheory.Coalgebra.TensorProduct
public import TauCeti.Algebra.Coalgebra.Conilpotent

/-!
# Kernel Conilpotency and the Nichols–Radford Universal Property

This module defines split coalgebra retractions (`Coalgebra.CoalgRetraction`) with their induced
`(S, S)`-bicomodule structures and conilpotency of the retraction-reduced comultiplication (in terms
of `TauCeti`'s `LinearMap.iteratedComul` and `LinearMap.IsConilpotent`), proves that
`Coalgebra.cotensorRetract` on `Coalgebra.CotensorCoalgebra K S M` is conilpotent, and establishes
the Nichols–Radford universal property over an arbitrary field `K` under standard Lean axioms,
together with concrete non-degenerate rational witnesses.

## Main declarations

- `Coalgebra.piTensorProduct_map_iteratedComul_eq_zero_of_le`.
- `Coalgebra.CoalgRetraction`, `Coalgebra.CoalgRetraction.reducedComul`,
  `Coalgebra.CoalgRetraction.coidealReducedComul`, `Coalgebra.CoalgRetraction.IsConilpotent`,
  `Coalgebra.CoalgRetraction.isConilpotent_iff_forall_iterComul`,
  `Coalgebra.cotensorCoalgRetraction`, `Coalgebra.cotensorRetract_isConilpotent`.
- `Coalgebra.cotensorLift`, `Coalgebra.cotensorLift_retract`,
  `Coalgebra.cotensorLift_comp_inclZero`, `Coalgebra.cotensorLift_projOne`,
  `Coalgebra.cotensorLift_lcoact`, `Coalgebra.cotensorLift_coact`, `Coalgebra.cotensorLift_unique`.
- `Coalgebra.cotensorCoalgebra_unit_witness`, `Coalgebra.cotensorCoalgebra_finTwo_witness`.
* References: Yang Mo, *The structure of simply colored coalgebras*, arXiv:2301.08462 (2023) (CC
  BY 4.0). -/

public section

open scoped TensorProduct

namespace Coalgebra

universe u v w z w₁

/-! ### 1. Iterated comultiplication helpers -/

section IterTensor

variable {R : Type u} [CommRing R]

private lemma piTensorProduct_map_const_zero {M N : Type*}
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] (n : ℕ) :
    PiTensorProduct.map (fun _ : Fin (n + 1) ↦ (0 : M →ₗ[R] N)) = 0 := by
  apply PiTensorProduct.ext; apply MultilinearMap.ext; intro x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.zero_apply, PiTensorProduct.map_tprod]
  exact MultilinearMap.map_coord_zero (PiTensorProduct.tprod R) (0 : Fin (n + 1)) rfl

private lemma coalgHom_comul {A B : Type*} [AddCommMonoid A] [Module R A]
    [AddCommMonoid B] [Module R B] [CoalgebraStruct R A] [CoalgebraStruct R B]
    (f : A →ₗc[R] B) (a : A) : Coalgebra.comul (R := R) (f a) =
      _root_.TensorProduct.map f.toLinearMap f.toLinearMap (Coalgebra.comul (R := R) a) :=
  (LinearMap.congr_fun f.map_comp_comul a).symm

private lemma coalgHom_counit {A B : Type*} [AddCommMonoid A] [Module R A]
    [AddCommMonoid B] [Module R B] [CoalgebraStruct R A] [CoalgebraStruct R B]
    (f : A →ₗc[R] B) (a : A) : Coalgebra.counit (R := R) (f a) = Coalgebra.counit (R := R) a :=
  LinearMap.congr_fun f.counit_comp a

private lemma map_comul_assoc {C A B D : Type*} [AddCommGroup C] [Module R C] [Coalgebra R C]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup D] [Module R D]
    (f : C →ₗ[R] A) (g : C →ₗ[R] B) (h : C →ₗ[R] D) (c : C) :
    (_root_.TensorProduct.assoc R A B D)
        (_root_.TensorProduct.map (_root_.TensorProduct.map f g ∘ₗ Coalgebra.comul) h
          (Coalgebra.comul c)) =
      _root_.TensorProduct.map f (_root_.TensorProduct.map g h ∘ₗ Coalgebra.comul)
        (Coalgebra.comul c) := by
  have h1 : (_root_.TensorProduct.assoc R A B D).toLinearMap ∘ₗ
      _root_.TensorProduct.map (_root_.TensorProduct.map f g ∘ₗ Coalgebra.comul) h =
      _root_.TensorProduct.map f (_root_.TensorProduct.map g h) ∘ₗ
        (_root_.TensorProduct.assoc R C C C).toLinearMap ∘ₗ
        (Coalgebra.comul (R := R) (A := C)).rTensor C := by
    rw [← LinearMap.comp_assoc, _root_.TensorProduct.map_map_comp_assoc_eq f g h,
      LinearMap.comp_assoc, LinearMap.rTensor_def, ← _root_.TensorProduct.map_comp,
      LinearMap.comp_id]
  have h2 : _root_.TensorProduct.map f (_root_.TensorProduct.map g h) ∘ₗ
      (Coalgebra.comul (R := R) (A := C)).lTensor C =
      _root_.TensorProduct.map f (_root_.TensorProduct.map g h ∘ₗ Coalgebra.comul) :=
    _root_.TensorProduct.ext' fun _ _ ↦ rfl
  have hco := congrArg (_root_.TensorProduct.map f (_root_.TensorProduct.map g h))
    (Coalgebra.coassoc_apply (R := R) c)
  exact (LinearMap.congr_fun h1 (Coalgebra.comul (R := R) c)).trans
    (hco.trans (LinearMap.congr_fun h2 (Coalgebra.comul (R := R) c)))

theorem piTensorProduct_map_iteratedComul_eq_zero_of_le {C : Type v} {F₀ : Type w}
    [AddCommGroup C] [Module R C] [Coalgebra R C]
    [AddCommGroup F₀] [Module R F₀] [Coalgebra R F₀]
    (ι : F₀ →ₗc[R] C) (p : C →ₗ[R] F₀) (hp : p ∘ₗ ι.toLinearMap = LinearMap.id) :
    let π : C →ₗ[R] C := LinearMap.id - ι.toLinearMap ∘ₗ p
    ∀ {n m : ℕ}, n ≤ m → ∀ {c : C},
      PiTensorProduct.map (fun _ : Fin (n + 1) ↦ π)
        ((Coalgebra.comul (R := R) (A := C)).iteratedComul n c) = 0 →
      PiTensorProduct.map (fun _ : Fin (m + 1) ↦ π)
        ((Coalgebra.comul (R := R) (A := C)).iteratedComul m c) = 0 := by
  intro π
  let Δπ : C →ₗ[R] C ⊗[R] C := _root_.TensorProduct.map π π ∘ₗ Coalgebra.comul (R := R) (A := C)
  have hπι : π ∘ₗ ι.toLinearMap = 0 := by
    ext x; change ι x - ι ((p ∘ₗ ι.toLinearMap) x) = 0; rw [hp]; simp
  have hΔπ : Δπ ∘ₗ π = Δπ := by
    ext c
    have h0 : _root_.TensorProduct.map π π (Coalgebra.comul (R := R) (ι (p c))) = 0 := by
      rw [coalgHom_comul, ← LinearMap.comp_apply, ← _root_.TensorProduct.map_comp, hπι,
        _root_.TensorProduct.map_zero_left, LinearMap.zero_apply]
    change _root_.TensorProduct.map π π (Coalgebra.comul (c - ι (p c))) =
      _root_.TensorProduct.map π π (Coalgebra.comul c)
    rw [map_sub, map_sub, h0, sub_zero]
  have hiter : ∀ k : ℕ, Δπ.iteratedComul (k + 1) =
      PiTensorProduct.map (fun _ : Fin (k + 2) ↦ π) ∘ₗ
        (Coalgebra.comul (R := R) (A := C)).iteratedComul (k + 1) := by
    intro k; induction k with
    | zero =>
      rw [LinearMap.iteratedComul_one, LinearMap.iteratedComul_one]
      change TensorPower.mulEquiv.toLinearMap ∘ₗ
          _root_.TensorProduct.map (TauCeti.TensorPower.oneEquiv R C).symm.toLinearMap
            (TauCeti.TensorPower.oneEquiv R C).symm.toLinearMap ∘ₗ
          _root_.TensorProduct.map π π ∘ₗ Coalgebra.comul (R := R) (A := C) = _
      rw [← LinearMap.comp_assoc (Coalgebra.comul (R := R) (A := C)),
        ← _root_.TensorProduct.map_comp,
        TauCeti.TensorPower.oneEquiv_symm_comp, _root_.TensorProduct.map_comp,
        LinearMap.comp_assoc, ← LinearMap.comp_assoc _ _ TensorPower.mulEquiv.toLinearMap,
        TauCeti.TensorPower.mulEquiv_comp_map_const 1 1 π, LinearMap.comp_assoc]
    | succ k ih =>
      have hiter_π : Δπ.iteratedComul (k + 1) ∘ₗ π = Δπ.iteratedComul (k + 1) := by
        rw [LinearMap.iteratedComul_succ, LinearMap.comp_assoc, LinearMap.comp_assoc, hΔπ]
      rw [LinearMap.iteratedComul_succ Δπ (k + 1), LinearMap.iteratedComul_succ _ (k + 1)]
      change TensorPower.mulEquiv.toLinearMap ∘ₗ
          _root_.TensorProduct.map (Δπ.iteratedComul (k + 1))
            (TauCeti.TensorPower.oneEquiv R C).symm.toLinearMap ∘ₗ
          _root_.TensorProduct.map π π ∘ₗ Coalgebra.comul (R := R) (A := C) = _
      rw [← LinearMap.comp_assoc (Coalgebra.comul (R := R) (A := C)),
        ← _root_.TensorProduct.map_comp, hiter_π, ih,
        TauCeti.TensorPower.oneEquiv_symm_comp, _root_.TensorProduct.map_comp,
        LinearMap.comp_assoc, ← LinearMap.comp_assoc _ _ TensorPower.mulEquiv.toLinearMap,
        TauCeti.TensorPower.mulEquiv_comp_map_const (k + 2) 1 π, LinearMap.comp_assoc]
  intro n m hnm c hc
  cases n with
  | zero =>
    cases m with
    | zero => exact hc
    | succ m =>
      have hπc : π c = 0 := by
        rw [LinearMap.iteratedComul_zero, ← LinearMap.comp_apply,
          ← TauCeti.TensorPower.oneEquiv_symm_comp] at hc
        exact (TauCeti.TensorPower.oneEquiv R C).symm.injective (hc.trans (map_zero _).symm)
      have h1 : Δπ.iteratedComul 1 c = 0 := by
        rw [LinearMap.iteratedComul_one, LinearMap.comp_apply, LinearMap.comp_apply,
          ← hΔπ, LinearMap.comp_apply, hπc, map_zero, map_zero, map_zero]
      have hm := LinearMap.iteratedComul_eq_zero_of_le h1 (Nat.succ_le_succ (Nat.zero_le m))
      rwa [hiter m, LinearMap.comp_apply] at hm
  | succ n =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [← LinearMap.comp_apply, ← hiter n] at hc
    have hm := LinearMap.iteratedComul_eq_zero_of_le hc hnm
    rwa [hiter m, LinearMap.comp_apply] at hm

end IterTensor

/-! ### 2. Coalgebra retractions, coideal splittings, and conilpotency -/

/-- A split coalgebra retraction between `R`-coalgebras `C` and `S`: coalgebra homomorphisms
`ι : S →ₗc[R] C` and `δ : C →ₗc[R] S` satisfying `δ.comp ι = CoalgHom.id R S`. -/
@[ext]
structure CoalgRetraction (R : Type u) (C : Type v) (S : Type w) [CommRing R]
    [AddCommGroup C] [Module R C] [Coalgebra R C]
    [AddCommGroup S] [Module R S] [Coalgebra R S] where
  /-- The split coalgebra inclusion `ι : S →ₗc[R] C`. -/
  ι : S →ₗc[R] C
  /-- The coalgebra retraction `δ : C →ₗc[R] S`. -/
  δ : C →ₗc[R] S
  /-- The retraction law `δ.comp ι = CoalgHom.id R S`. -/
  retract : δ.comp ι = CoalgHom.id R S

namespace CoalgRetraction

section Basic

variable {R : Type u} {C : Type v} {S : Type w} [CommRing R]
variable [AddCommGroup C] [Module R C] [Coalgebra R C]
variable [AddCommGroup S] [Module R S] [Coalgebra R S] (r : CoalgRetraction R C S)

@[simp] theorem δ_ι (s : S) : r.δ (r.ι s) = s := DFunLike.congr_fun r.retract s

theorem ι_injective : Function.Injective r.ι := Function.LeftInverse.injective r.δ_ι

theorem δ_surjective : Function.Surjective r.δ := Function.RightInverse.surjective r.δ_ι

/-- The idempotent coalgebra endomorphism `idem = ι ∘ δ : C →ₗc[R] C`. -/
def idem : C →ₗc[R] C := r.ι.comp r.δ

theorem idem_def : r.idem = r.ι.comp r.δ := (rfl)

@[simp] theorem idem_apply (c : C) : r.idem c = r.ι (r.δ c) := (rfl)

theorem idem_idem (c : C) : r.idem (r.idem c) = r.idem c := by simp [idem_apply]

theorem idem_ι (s : S) : r.idem (r.ι s) = r.ι s := by simp [idem_apply]

/-- The retraction coideal `I = ker δ : Submodule R C`. -/
def coideal : Submodule R C := LinearMap.ker (r.δ : C →ₗ[R] S)

theorem coideal_def : r.coideal = LinearMap.ker (r.δ : C →ₗ[R] S) := (rfl)

@[simp] theorem mem_coideal_iff {c : C} : c ∈ r.coideal ↔ r.δ c = 0 := Iff.rfl

/-- `r.coideal` is a coideal of `C`. -/
instance isCoideal_coideal : r.coideal.IsCoideal :=
  PaperLib.CoalgHom.isCoideal_ker_of_surjective r.δ_surjective

/-- The idempotent linear projection `π = id - ι ∘ δ : C →ₗ[R] C` onto `I = ker δ`. -/
def coidealProjEnd : C →ₗ[R] C := LinearMap.id - r.idem.toLinearMap

theorem coidealProjEnd_def : r.coidealProjEnd = LinearMap.id - r.idem.toLinearMap := (rfl)

@[simp] theorem coidealProjEnd_apply (c : C) : r.coidealProjEnd c = c - r.ι (r.δ c) := (rfl)

theorem δ_coidealProjEnd (c : C) : r.δ (r.coidealProjEnd c) = 0 := by simp

theorem coidealProjEnd_mem_coideal (c : C) : r.coidealProjEnd c ∈ r.coideal := r.δ_coidealProjEnd c

theorem coidealProjEnd_ι (s : S) : r.coidealProjEnd (r.ι s) = 0 := by simp

theorem coidealProjEnd_idem (c : C) : r.coidealProjEnd (r.idem c) = 0 := by simp

theorem coidealProjEnd_eq_self_of_mem {c : C} (hc : c ∈ r.coideal) : r.coidealProjEnd c = c := by
  rw [coidealProjEnd_apply, r.mem_coideal_iff.mp hc, map_zero, sub_zero]

@[simp] theorem coidealProjEnd_comp_self :
    r.coidealProjEnd ∘ₗ r.coidealProjEnd = r.coidealProjEnd := by ext c; simp

theorem coidealProjEnd_idem_apply (c : C) :
    r.coidealProjEnd (r.coidealProjEnd c) = r.coidealProjEnd c := by simp

/-- The surjective linear projection `π_I : C →ₗ[R] r.coideal` onto `I = ker δ`. -/
def coidealProj : C →ₗ[R] r.coideal :=
  r.coidealProjEnd.codRestrict r.coideal r.coidealProjEnd_mem_coideal

theorem coidealProj_def :
    r.coidealProj = r.coidealProjEnd.codRestrict r.coideal r.coidealProjEnd_mem_coideal := (rfl)

@[simp] theorem coe_coidealProj_apply (c : C) : (r.coidealProj c : C) = c - r.ι (r.δ c) := (rfl)

@[simp] theorem subtype_comp_coidealProj : r.coideal.subtype ∘ₗ r.coidealProj = r.coidealProjEnd :=
  by ext c; rfl

@[simp] theorem coidealProj_comp_subtype : r.coidealProj ∘ₗ r.coideal.subtype = LinearMap.id := by
  ext ⟨x, hx⟩; exact r.coidealProjEnd_eq_self_of_mem hx

@[simp] theorem coidealProj_ι (s : S) : r.coidealProj (r.ι s) = 0 := Subtype.ext (by simp)

theorem coidealProj_idem (c : C) : r.coidealProj (r.idem c) = 0 := Subtype.ext (by simp)

@[simp] theorem coidealProj_comp_coidealProjEnd :
    r.coidealProj ∘ₗ r.coidealProjEnd = r.coidealProj := by ext x; simp

theorem eq_ι_δ_add_coidealProj (c : C) : c = r.ι (r.δ c) + (r.coidealProj c : C) := by simp

/-- Left `S`-coaction `ω_l = (δ ⊗ id) ∘ Δ : C →ₗ[R] S ⊗[R] C`. -/
noncomputable def leftCoact : C →ₗ[R] S ⊗[R] C := r.δ.toLinearMap.rTensor C ∘ₗ Coalgebra.comul

theorem leftCoact_def : r.leftCoact = r.δ.toLinearMap.rTensor C ∘ₗ Coalgebra.comul := (rfl)

/-- Right `S`-coaction `ω_r = (id ⊗ δ) ∘ Δ : C →ₗ[R] C ⊗[R] S`. -/
noncomputable def rightCoact : C →ₗ[R] C ⊗[R] S := r.δ.toLinearMap.lTensor C ∘ₗ Coalgebra.comul

theorem rightCoact_def : r.rightCoact = r.δ.toLinearMap.lTensor C ∘ₗ Coalgebra.comul := (rfl)

theorem leftCoact_ι (s : S) :
    r.leftCoact (r.ι s) = r.ι.toLinearMap.lTensor S (Coalgebra.comul (R := R) s) := by
  rw [leftCoact_def, LinearMap.comp_apply, coalgHom_comul, ← LinearMap.comp_apply,
    LinearMap.rTensor_comp_map, show r.δ.toLinearMap ∘ₗ r.ι.toLinearMap = LinearMap.id from
      LinearMap.ext r.δ_ι]; rfl

theorem rightCoact_ι (s : S) :
    r.rightCoact (r.ι s) = r.ι.toLinearMap.rTensor S (Coalgebra.comul (R := R) s) := by
  rw [rightCoact_def, LinearMap.comp_apply, coalgHom_comul, ← LinearMap.comp_apply,
    LinearMap.lTensor_comp_map, show r.δ.toLinearMap ∘ₗ r.ι.toLinearMap = LinearMap.id from
      LinearMap.ext r.δ_ι]; rfl

theorem bicomodule_compat :
    (_root_.TensorProduct.assoc R S C S).toLinearMap ∘ₗ r.leftCoact.rTensor S ∘ₗ r.rightCoact =
      r.rightCoact.lTensor S ∘ₗ r.leftCoact := by
  ext c
  have hc1 : r.leftCoact.rTensor S ∘ₗ r.δ.toLinearMap.lTensor C =
      _root_.TensorProduct.map r.leftCoact r.δ.toLinearMap :=
    _root_.TensorProduct.ext' fun _ _ ↦ rfl
  have hc2 : r.rightCoact.lTensor S ∘ₗ r.δ.toLinearMap.rTensor C =
      _root_.TensorProduct.map r.δ.toLinearMap r.rightCoact :=
    _root_.TensorProduct.ext' fun _ _ ↦ rfl
  change _root_.TensorProduct.assoc R S C S
      ((r.leftCoact.rTensor S ∘ₗ r.δ.toLinearMap.lTensor C) (Coalgebra.comul c)) =
    (r.rightCoact.lTensor S ∘ₗ r.δ.toLinearMap.rTensor C) (Coalgebra.comul c)
  rw [hc1, hc2]; exact map_comul_assoc r.δ.toLinearMap LinearMap.id r.δ.toLinearMap c

theorem map_δ_δ_comul_of_mem_coideal {x : C} (hx : x ∈ r.coideal) :
    _root_.TensorProduct.map r.δ.toLinearMap r.δ.toLinearMap (Coalgebra.comul x) = 0 := by
  rw [← coalgHom_comul, r.mem_coideal_iff.mp hx, map_zero]

theorem map_idem_idem_comul_of_mem_coideal {x : C} (hx : x ∈ r.coideal) :
    _root_.TensorProduct.map r.idem.toLinearMap r.idem.toLinearMap (Coalgebra.comul x) = 0 := by
  rw [show _root_.TensorProduct.map r.idem.toLinearMap r.idem.toLinearMap =
      _root_.TensorProduct.map r.ι.toLinearMap r.ι.toLinearMap ∘ₗ
        _root_.TensorProduct.map r.δ.toLinearMap r.δ.toLinearMap from
      _root_.TensorProduct.ext' fun _ _ ↦ rfl, LinearMap.comp_apply,
    r.map_δ_δ_comul_of_mem_coideal hx, map_zero]

/-- Reduced comultiplication `Δ̄ = Δ - (id ⊗ ι δ) Δ - (ι δ ⊗ id) Δ : C →ₗ[R] C ⊗[R] C`. -/
noncomputable def reducedComul : C →ₗ[R] C ⊗[R] C :=
  Coalgebra.comul - r.idem.toLinearMap.lTensor C ∘ₗ Coalgebra.comul -
    r.idem.toLinearMap.rTensor C ∘ₗ Coalgebra.comul

theorem reducedComul_def : r.reducedComul = Coalgebra.comul -
    r.idem.toLinearMap.lTensor C ∘ₗ Coalgebra.comul -
    r.idem.toLinearMap.rTensor C ∘ₗ Coalgebra.comul := (rfl)

theorem reducedComul_apply (c : C) : r.reducedComul c = Coalgebra.comul c -
    r.idem.toLinearMap.lTensor C (Coalgebra.comul c) -
    r.idem.toLinearMap.rTensor C (Coalgebra.comul c) := (rfl)

/-- Projecting the input does not alter `(π ⊗ π) ∘ Δ`. -/
theorem map_coidealProjEnd_comp_comul_comp_coidealProjEnd :
    _root_.TensorProduct.map r.coidealProjEnd r.coidealProjEnd ∘ₗ
        Coalgebra.comul (R := R) (A := C) ∘ₗ r.coidealProjEnd =
      _root_.TensorProduct.map r.coidealProjEnd r.coidealProjEnd ∘ₗ
        Coalgebra.comul (R := R) (A := C) := by
  ext c
  have hι : _root_.TensorProduct.map r.coidealProjEnd r.coidealProjEnd
      (Coalgebra.comul (R := R) (r.ι (r.δ c))) = 0 := by
    rw [coalgHom_comul, ← LinearMap.comp_apply, ← _root_.TensorProduct.map_comp,
      show r.coidealProjEnd ∘ₗ r.ι.toLinearMap = 0 from LinearMap.ext r.coidealProjEnd_ι,
      _root_.TensorProduct.map_zero_left, LinearMap.zero_apply]
  change _root_.TensorProduct.map r.coidealProjEnd r.coidealProjEnd
      (Coalgebra.comul (R := R) (c - r.ι (r.δ c))) =
    _root_.TensorProduct.map r.coidealProjEnd r.coidealProjEnd (Coalgebra.comul (R := R) c)
  rw [map_sub, map_sub, hι, sub_zero]

/-- On `x ∈ r.coideal`, `r.reducedComul x = (π ⊗ π)(Δ x)` for `π = r.coidealProjEnd`. -/
theorem reducedComul_eq_map_coidealProjEnd {x : C} (hx : x ∈ r.coideal) :
    r.reducedComul x =
      _root_.TensorProduct.map r.coidealProjEnd r.coidealProjEnd (Coalgebra.comul x) := by
  have hexpand : _root_.TensorProduct.map r.coidealProjEnd r.coidealProjEnd =
      LinearMap.id - r.idem.toLinearMap.lTensor C - r.idem.toLinearMap.rTensor C +
        _root_.TensorProduct.map r.idem.toLinearMap r.idem.toLinearMap := by
    apply _root_.TensorProduct.ext'; intro a b
    simp [_root_.TensorProduct.map_tmul, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
      _root_.TensorProduct.sub_tmul, _root_.TensorProduct.tmul_sub]; abel
  rw [hexpand, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.id_apply,
    r.map_idem_idem_comul_of_mem_coideal hx, add_zero]; rfl

/-- `r.reducedComul` maps `r.coideal` into `range (I.subtype ⊗ I.subtype)`. -/
theorem reducedComul_mem_coideal_tensor {x : C} (hx : x ∈ r.coideal) :
    r.reducedComul x ∈
      LinearMap.range (_root_.TensorProduct.map r.coideal.subtype r.coideal.subtype) := by
  refine ⟨_root_.TensorProduct.map r.coidealProj r.coidealProj (Coalgebra.comul x), ?_⟩
  rw [← LinearMap.comp_apply, ← _root_.TensorProduct.map_comp, r.subtype_comp_coidealProj,
    ← r.reducedComul_eq_map_coidealProjEnd hx]

/-- Coassociativity of `r.reducedComul` on `r.coideal`. -/
theorem coassoc_reducedComul_of_mem_coideal {x : C} (hx : x ∈ r.coideal) :
    _root_.TensorProduct.assoc R C C C (r.reducedComul.rTensor C (r.reducedComul x)) =
      r.reducedComul.lTensor C (r.reducedComul x) := by
  let π := r.coidealProjEnd; have hcomm := r.map_coidealProjEnd_comp_comul_comp_coidealProjEnd
  have hLm : r.reducedComul.rTensor C ∘ₗ _root_.TensorProduct.map π π =
      _root_.TensorProduct.map (_root_.TensorProduct.map π π ∘ₗ Coalgebra.comul) π :=
    _root_.TensorProduct.ext' fun a b ↦ by
      simp only [LinearMap.comp_apply, _root_.TensorProduct.map_tmul, LinearMap.rTensor_tmul]
      rw [r.reducedComul_eq_map_coidealProjEnd (r.coidealProjEnd_mem_coideal a)]
      exact congrArg (· ⊗ₜ[R] π b) (LinearMap.congr_fun hcomm a)
  have hRm : r.reducedComul.lTensor C ∘ₗ _root_.TensorProduct.map π π =
      _root_.TensorProduct.map π (_root_.TensorProduct.map π π ∘ₗ Coalgebra.comul) :=
    _root_.TensorProduct.ext' fun a b ↦ by
      simp only [LinearMap.comp_apply, _root_.TensorProduct.map_tmul, LinearMap.lTensor_tmul]
      rw [r.reducedComul_eq_map_coidealProjEnd (r.coidealProjEnd_mem_coideal b)]
      exact congrArg (π a ⊗ₜ[R] ·) (LinearMap.congr_fun hcomm b)
  rw [r.reducedComul_eq_map_coidealProjEnd hx]
  exact (congrArg (_root_.TensorProduct.assoc R C C C)
    (LinearMap.congr_fun hLm (Coalgebra.comul x))).trans
    ((map_comul_assoc π π π x).trans (LinearMap.congr_fun hRm (Coalgebra.comul x)).symm)

/-- Restricted reduced comultiplication on `r.coideal`. -/
noncomputable def coidealReducedComul : r.coideal →ₗ[R] r.coideal ⊗[R] r.coideal :=
  _root_.TensorProduct.map r.coidealProj r.coidealProj ∘ₗ Coalgebra.comul ∘ₗ r.coideal.subtype

theorem coidealReducedComul_def : r.coidealReducedComul =
    _root_.TensorProduct.map r.coidealProj r.coidealProj ∘ₗ Coalgebra.comul ∘ₗ r.coideal.subtype :=
  (rfl)

theorem map_subtype_coidealReducedComul :
    _root_.TensorProduct.map r.coideal.subtype r.coideal.subtype ∘ₗ r.coidealReducedComul =
      r.reducedComul ∘ₗ r.coideal.subtype := by
  ext x
  simp only [coidealReducedComul, LinearMap.comp_apply, Submodule.coe_subtype]
  rw [← LinearMap.comp_apply (_root_.TensorProduct.map r.coideal.subtype _),
    ← _root_.TensorProduct.map_comp, r.subtype_comp_coidealProj,
    ← r.reducedComul_eq_map_coidealProjEnd x.property]

theorem coassoc_coidealReducedComul :
    (_root_.TensorProduct.assoc R r.coideal r.coideal r.coideal).toLinearMap ∘ₗ
        r.coidealReducedComul.rTensor r.coideal ∘ₗ r.coidealReducedComul =
      r.coidealReducedComul.lTensor r.coideal ∘ₗ r.coidealReducedComul := by
  have hinj : Function.Injective (_root_.TensorProduct.map r.coideal.subtype
      (_root_.TensorProduct.map r.coideal.subtype r.coideal.subtype)) :=
    Function.LeftInverse.injective (g := _root_.TensorProduct.map r.coidealProj
      (_root_.TensorProduct.map r.coidealProj r.coidealProj)) fun t ↦ by
      rw [← LinearMap.comp_apply, ← _root_.TensorProduct.map_comp, ← _root_.TensorProduct.map_comp,
        r.coidealProj_comp_subtype, _root_.TensorProduct.map_id, _root_.TensorProduct.map_id,
        LinearMap.id_apply]
  ext x; apply hinj
  have hL : _root_.TensorProduct.map r.coideal.subtype
      (_root_.TensorProduct.map r.coideal.subtype r.coideal.subtype) ∘ₗ
      (_root_.TensorProduct.assoc R r.coideal r.coideal r.coideal).toLinearMap ∘ₗ
      r.coidealReducedComul.rTensor r.coideal ∘ₗ r.coidealReducedComul =
      (_root_.TensorProduct.assoc R C C C).toLinearMap ∘ₗ
        r.reducedComul.rTensor C ∘ₗ r.reducedComul ∘ₗ r.coideal.subtype := by
    rw [← LinearMap.comp_assoc (r.coidealReducedComul.rTensor r.coideal ∘ₗ r.coidealReducedComul),
      _root_.TensorProduct.map_map_comp_assoc_eq r.coideal.subtype r.coideal.subtype
        r.coideal.subtype,
      LinearMap.comp_assoc, ← LinearMap.comp_assoc r.coidealReducedComul,
      LinearMap.rTensor_def, ← _root_.TensorProduct.map_comp, LinearMap.comp_id,
      r.map_subtype_coidealReducedComul,
      show _root_.TensorProduct.map (r.reducedComul ∘ₗ r.coideal.subtype) r.coideal.subtype =
        r.reducedComul.rTensor C ∘ₗ _root_.TensorProduct.map r.coideal.subtype r.coideal.subtype
        from _root_.TensorProduct.ext' fun _ _ ↦ rfl,
      LinearMap.comp_assoc, r.map_subtype_coidealReducedComul]
  have hR : _root_.TensorProduct.map r.coideal.subtype
      (_root_.TensorProduct.map r.coideal.subtype r.coideal.subtype) ∘ₗ
      r.coidealReducedComul.lTensor r.coideal ∘ₗ r.coidealReducedComul =
      r.reducedComul.lTensor C ∘ₗ r.reducedComul ∘ₗ r.coideal.subtype := by
    rw [← LinearMap.comp_assoc, LinearMap.lTensor_def, ← _root_.TensorProduct.map_comp,
      LinearMap.comp_id, r.map_subtype_coidealReducedComul,
      show _root_.TensorProduct.map r.coideal.subtype (r.reducedComul ∘ₗ r.coideal.subtype) =
        r.reducedComul.lTensor C ∘ₗ _root_.TensorProduct.map r.coideal.subtype r.coideal.subtype
        from _root_.TensorProduct.ext' fun _ _ ↦ rfl,
      LinearMap.comp_assoc, r.map_subtype_coidealReducedComul]
  change ((_root_.TensorProduct.map r.coideal.subtype
      (_root_.TensorProduct.map r.coideal.subtype r.coideal.subtype) ∘ₗ
      (_root_.TensorProduct.assoc R r.coideal r.coideal r.coideal).toLinearMap ∘ₗ
      r.coidealReducedComul.rTensor r.coideal ∘ₗ r.coidealReducedComul) x) =
    ((_root_.TensorProduct.map r.coideal.subtype
      (_root_.TensorProduct.map r.coideal.subtype r.coideal.subtype) ∘ₗ
      r.coidealReducedComul.lTensor r.coideal ∘ₗ r.coidealReducedComul) x)
  rw [hL, hR]; exact r.coassoc_reducedComul_of_mem_coideal x.property

theorem iteratedComul_reducedComul_comp_subtype (n : ℕ) :
    r.reducedComul.iteratedComul n ∘ₗ r.coideal.subtype =
      PiTensorProduct.map (fun _ : Fin (n + 1) ↦ r.coideal.subtype) ∘ₗ
        r.coidealReducedComul.iteratedComul n :=
  LinearMap.iteratedComul_comp r.map_subtype_coidealReducedComul.symm n

theorem iteratedComul_reducedComul_eq_zero_iff_coidealReducedComul (n : ℕ) (x : r.coideal) :
    r.reducedComul.iteratedComul n x.val = 0 ↔ r.coidealReducedComul.iteratedComul n x = 0 := by
  have h := LinearMap.congr_fun (r.iteratedComul_reducedComul_comp_subtype n) x
  simp only [LinearMap.comp_apply, Submodule.coe_subtype] at h
  rw [h]
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, map_zero]⟩
  have h1 := congrArg (PiTensorProduct.map (fun _ : Fin (n + 1) ↦ r.coidealProj)) h0
  rwa [map_zero, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp,
    show (fun _ : Fin (n + 1) ↦ r.coidealProj ∘ₗ r.coideal.subtype) = fun _ ↦ LinearMap.id from
      funext fun _ ↦ r.coidealProj_comp_subtype, PiTensorProduct.map_id, LinearMap.id_apply] at h1

theorem piTensorProduct_map_coidealProj_iteratedComul_ι (n : ℕ) (s : S) :
    PiTensorProduct.map (fun _ : Fin (n + 1) ↦ r.coidealProj)
      ((Coalgebra.comul (R := R) (A := C)).iteratedComul n (r.ι s)) = 0 := by
  have hι : (Coalgebra.comul (R := R) (A := C)).iteratedComul n (r.ι s) =
      PiTensorProduct.map (fun _ : Fin (n + 1) ↦ r.ι.toLinearMap)
        ((Coalgebra.comul (R := R) (A := S)).iteratedComul n s) :=
    LinearMap.congr_fun
      (LinearMap.iteratedComul_comp (g := r.ι.toLinearMap) r.ι.map_comp_comul.symm n) s
  rw [hι, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp,
    show (fun _ : Fin (n + 1) ↦ r.coidealProj ∘ₗ r.ι.toLinearMap) = fun _ ↦ 0 from
      funext fun _ ↦ LinearMap.ext r.coidealProj_ι,
    piTensorProduct_map_const_zero, LinearMap.zero_apply]

theorem piTensorProduct_map_coidealProjEnd_iteratedComul_reducedComul (n : ℕ) {x : C}
    (hx : x ∈ r.coideal) :
    PiTensorProduct.map (fun _ : Fin (n + 1) ↦ r.coidealProjEnd)
      (r.reducedComul.iteratedComul n x) = r.reducedComul.iteratedComul n x := by
  have hsub := LinearMap.congr_fun (r.iteratedComul_reducedComul_comp_subtype n) ⟨x, hx⟩
  simp only [LinearMap.comp_apply, Submodule.coe_subtype] at hsub
  rw [hsub, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
  have hfix : r.coidealProjEnd ∘ₗ r.coideal.subtype = r.coideal.subtype :=
    LinearMap.ext fun y ↦ r.coidealProjEnd_eq_self_of_mem y.property
  simp only [hfix]

/-- For every `c : C` and `n : ℕ`, `π^{\otimes (n+1)} (Δ̄^{(n)} c) = π^{\otimes (n+1)} (Δ^{(n)} c)`.
-/
theorem piTensorProduct_map_coidealProj_iteratedComul_reducedComul : ∀ (n : ℕ) (c : C),
    PiTensorProduct.map (fun _ : Fin (n + 1) ↦ r.coidealProj) (r.reducedComul.iteratedComul n c) =
      PiTensorProduct.map (fun _ : Fin (n + 1) ↦ r.coidealProj)
        ((Coalgebra.comul (R := R) (A := C)).iteratedComul n c)
  | 0, _ => by rw [LinearMap.iteratedComul_zero, LinearMap.iteratedComul_zero]
  | n + 1, c => by
      let G := PiTensorProduct.map (fun _ : Fin (n + 1) ↦ r.coidealProj) ∘ₗ
        (Coalgebra.comul (R := R) (A := C)).iteratedComul n
      let π₁ := (TauCeti.TensorPower.oneEquiv R r.coideal).symm.toLinearMap ∘ₗ r.coidealProj
      have hind : PiTensorProduct.map (fun _ : Fin (n + 1) ↦ r.coidealProj) ∘ₗ
            r.reducedComul.iteratedComul n = G :=
        LinearMap.ext fun y ↦ piTensorProduct_map_coidealProj_iteratedComul_reducedComul n y
      have hfactor : ∀ (Δ : C →ₗ[R] C ⊗[R] C)
          (hΔ : PiTensorProduct.map (fun _ : Fin (n + 1) ↦ r.coidealProj) ∘ₗ
            Δ.iteratedComul n = G),
          PiTensorProduct.map (fun _ : Fin (n + 2) ↦ r.coidealProj) (Δ.iteratedComul (n + 1) c) =
            (TensorPower.mulEquiv (R := R) (M := r.coideal) (n := n + 1) (m := 1)).toLinearMap
              (_root_.TensorProduct.map G π₁ (Δ c)) := fun Δ hΔ ↦ by
        rw [LinearMap.iteratedComul_succ, LinearMap.comp_apply, LinearMap.comp_apply,
          ← LinearMap.comp_apply (PiTensorProduct.map _),
          ← TauCeti.TensorPower.mulEquiv_comp_map_const (n + 1) 1 r.coidealProj,
          LinearMap.comp_apply, ← LinearMap.comp_apply (_root_.TensorProduct.map _ _),
          ← _root_.TensorProduct.map_comp, hΔ, ← TauCeti.TensorPower.oneEquiv_symm_comp]
      have hk1 : _root_.TensorProduct.map G π₁
          (r.idem.toLinearMap.rTensor C (Coalgebra.comul c)) = 0 := LinearMap.congr_fun
        (_root_.TensorProduct.ext' fun a b ↦ by
          simp [G, r.piTensorProduct_map_coidealProj_iteratedComul_ι n] :
          _root_.TensorProduct.map G π₁ ∘ₗ r.idem.toLinearMap.rTensor C = 0)
        (Coalgebra.comul c)
      have hk2 : _root_.TensorProduct.map G π₁
          (r.idem.toLinearMap.lTensor C (Coalgebra.comul c)) = 0 := LinearMap.congr_fun
        (_root_.TensorProduct.ext' fun a b ↦ by
          change G a ⊗ₜ[R] (TauCeti.TensorPower.oneEquiv R r.coideal).symm
            (r.coidealProj (r.idem b)) = 0
          rw [r.coidealProj_idem, map_zero, _root_.TensorProduct.tmul_zero] :
          _root_.TensorProduct.map G π₁ ∘ₗ r.idem.toLinearMap.lTensor C = 0)
        (Coalgebra.comul c)
      rw [hfactor r.reducedComul hind, hfactor (Coalgebra.comul (R := R) (A := C)) rfl]
      simp only [reducedComul_apply, map_sub, hk1, hk2, sub_zero]

theorem iteratedComul_reducedComul_eq_zero_iff_iterComul {n : ℕ} {x : C} (hx : x ∈ r.coideal) :
    r.reducedComul.iteratedComul n x = 0 ↔
      PiTensorProduct.map (fun _ : Fin (n + 1) ↦ r.coidealProj)
        ((Coalgebra.comul (R := R) (A := C)).iteratedComul n x) = 0 := by
  rw [← r.piTensorProduct_map_coidealProj_iteratedComul_reducedComul n x]
  refine ⟨fun h ↦ by rw [h, map_zero], fun h ↦ ?_⟩
  have h1 := congrArg (PiTensorProduct.map (fun _ : Fin (n + 1) ↦ r.coideal.subtype)) h
  rwa [map_zero, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp,
    show (fun _ : Fin (n + 1) ↦ r.coideal.subtype ∘ₗ r.coidealProj) = fun _ ↦ r.coidealProjEnd from
      funext fun _ ↦ r.subtype_comp_coidealProj,
    r.piTensorProduct_map_coidealProjEnd_iteratedComul_reducedComul n hx] at h1

/-- Conilpotency of a coalgebra retraction: the restricted reduced comultiplication on
`r.coideal = ker δ` is conilpotent in the sense of `LinearMap.IsConilpotent`. -/
def IsConilpotent : Prop :=
  r.coidealReducedComul.IsConilpotent

theorem isConilpotent_def : r.IsConilpotent ↔ r.coidealReducedComul.IsConilpotent := Iff.rfl

theorem isConilpotent_iff :
    r.IsConilpotent ↔ ∀ x ∈ r.coideal, ∃ n : ℕ, r.reducedComul.iteratedComul n x = 0 := by
  simp only [IsConilpotent, LinearMap.isConilpotent_iff, Subtype.forall,
    ← r.iteratedComul_reducedComul_eq_zero_iff_coidealReducedComul]

theorem isConilpotent_iff_forall_iterComul : r.IsConilpotent ↔ ∀ c : C,
    ∃ n : ℕ, PiTensorProduct.map (fun _ : Fin (n + 1) ↦ r.coidealProj)
      ((Coalgebra.comul (R := R) (A := C)).iteratedComul n c) = 0 := by
  rw [r.isConilpotent_iff]
  constructor
  · intro h c
    obtain ⟨n, hn⟩ := h (r.coidealProj c : C) (r.coidealProj c).property; refine ⟨n, ?_⟩
    rw [r.eq_ι_δ_add_coidealProj c, map_add, map_add,
      r.piTensorProduct_map_coidealProj_iteratedComul_ι n (r.δ c), zero_add]
    exact (r.iteratedComul_reducedComul_eq_zero_iff_iterComul (r.coidealProj c).property).mp hn
  · intro h x hx; obtain ⟨n, hn⟩ := h x
    exact ⟨n, (r.iteratedComul_reducedComul_eq_zero_iff_iterComul hx).mpr hn⟩

end Basic

end CoalgRetraction

/-! ### 3. Kernel conilpotency of `CotensorCoalgebra K S M` -/

section CotensorConilpotent

variable (K : Type u) (S : Type v) (M : Type w)
  [Field K] [AddCommGroup S] [Module K S] [Coalgebra K S]
  [AddCommGroup M] [Module K M] [LeftComodule K S M] [TauCeti.Comodule K S M] [Bicomodule K S S M]

/-- Canonical coalgebra retraction of `CotensorCoalgebra K S M` onto `S`. -/
noncomputable def cotensorCoalgRetraction : CoalgRetraction K (CotensorCoalgebra K S M) S where
  ι := cotensorInclZero K S M; δ := cotensorRetract K S M
  retract := cotensorRetract_comp_cotensorInclZero

/-- Retraction-reduced comultiplication on `CotensorCoalgebra K S M`. -/
noncomputable def cotensorReducedComul :
    CotensorCoalgebra K S M →ₗ[K] CotensorCoalgebra K S M ⊗[K] CotensorCoalgebra K S M :=
  (cotensorCoalgRetraction K S M).reducedComul

variable {K S M}

private lemma cotensorCoalgRetraction_idem_incl_zero (x : cotensorPower K S M 0) :
    (cotensorCoalgRetraction K S M).idem (cotensorIncl K S M 0 x) = cotensorIncl K S M 0 x := by
  change cotensorInclZero K S M (cotensorRetract K S M (cotensorIncl K S M 0 x)) = _
  simp [cotensorInclZero_apply, cotensorRetract_apply, cotensorProj_cotensorIncl_self]

private lemma cotensorCoalgRetraction_idem_incl_succ (n : ℕ) (x : cotensorPower K S M (n + 1)) :
    (cotensorCoalgRetraction K S M).idem (cotensorIncl K S M (n + 1) x) = 0 := by
  change cotensorInclZero K S M (cotensorRetract K S M (cotensorIncl K S M (n + 1) x)) = 0
  simp [cotensorRetract_apply, cotensorProj_cotensorIncl_of_ne (Nat.succ_ne_zero n)]

private lemma cotensorReducedComul_incl_succ (n : ℕ) (x : cotensorPower K S M (n + 1)) :
    cotensorReducedComul K S M (cotensorIncl K S M (n + 1) x) =
      ∑ ij ∈ ((Finset.antidiagonal (n + 1)).erase (0, n + 1)).erase (n + 1, 0),
        if hij : ij.1 + ij.2 = n + 1 then
          _root_.TensorProduct.map (cotensorIncl K S M ij.1) (cotensorIncl K S M ij.2)
            (cotensorSplit K S M ij.1 ij.2 (cotensorPowerCongr K S M hij.symm x))
        else 0 := by
  rw [cotensorReducedComul, CoalgRetraction.reducedComul_apply, cotensorComul_cotensorIncl]
  let f : ℕ × ℕ → CotensorCoalgebra K S M ⊗[K] CotensorCoalgebra K S M := fun ij ↦
    if hij : ij.1 + ij.2 = n + 1 then
      _root_.TensorProduct.map (cotensorIncl K S M ij.1) (cotensorIncl K S M ij.2)
        (cotensorSplit K S M ij.1 ij.2 (cotensorPowerCongr K S M hij.symm x))
    else 0
  have hid0 : (cotensorCoalgRetraction K S M).idem.toLinearMap ∘ₗ cotensorIncl K S M 0 =
      cotensorIncl K S M 0 := LinearMap.ext cotensorCoalgRetraction_idem_incl_zero
  have hL : (cotensorCoalgRetraction K S M).idem.toLinearMap.lTensor (CotensorCoalgebra K S M)
      (∑ ij ∈ Finset.antidiagonal (n + 1), f ij) = f (n + 1, 0) := by
    rw [map_sum, Finset.sum_eq_single (n + 1, 0)]
    · simp only [f, Nat.add_zero, ↓reduceDIte, cotensorPowerCongr_self]
      rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_map, hid0]
    · rintro ⟨a, b⟩ hab hne; have hab' : a + b = n + 1 := Finset.mem_antidiagonal.mp hab
      simp only [f, hab', ↓reduceDIte]
      cases b with
      | zero =>
        rw [Nat.add_zero] at hab'; exact absurd (Prod.ext hab' rfl : (a, 0) = (n + 1, 0)) hne
      | succ b =>
        rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_map,
          show (cotensorCoalgRetraction K S M).idem.toLinearMap ∘ₗ cotensorIncl K S M (b + 1) = 0
            from LinearMap.ext (cotensorCoalgRetraction_idem_incl_succ b),
          _root_.TensorProduct.map_zero_right, LinearMap.zero_apply]
    · exact fun hnot ↦ absurd (Finset.mem_antidiagonal.mpr (Nat.add_zero (n + 1))) hnot
  have hR : (cotensorCoalgRetraction K S M).idem.toLinearMap.rTensor (CotensorCoalgebra K S M)
      (∑ ij ∈ Finset.antidiagonal (n + 1), f ij) = f (0, n + 1) := by
    rw [map_sum, Finset.sum_eq_single (0, n + 1)]
    · simp only [f, Nat.zero_add, ↓reduceDIte]
      rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_map, hid0]
    · rintro ⟨a, b⟩ hab hne; have hab' : a + b = n + 1 := Finset.mem_antidiagonal.mp hab
      simp only [f, hab', ↓reduceDIte]
      cases a with
      | zero =>
        rw [Nat.zero_add] at hab'; exact absurd (Prod.ext rfl hab' : (0, b) = (0, n + 1)) hne
      | succ a =>
        rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_map,
          show (cotensorCoalgRetraction K S M).idem.toLinearMap ∘ₗ cotensorIncl K S M (a + 1) = 0
            from LinearMap.ext (cotensorCoalgRetraction_idem_incl_succ a),
          _root_.TensorProduct.map_zero_left, LinearMap.zero_apply]
    · exact fun hnot ↦ absurd (Finset.mem_antidiagonal.mpr (Nat.zero_add (n + 1))) hnot
  have hmem0 : (0, n + 1) ∈ Finset.antidiagonal (n + 1) :=
    Finset.mem_antidiagonal.mpr (Nat.zero_add (n + 1))
  have hmem1 : (n + 1, 0) ∈ (Finset.antidiagonal (n + 1)).erase (0, n + 1) :=
    Finset.mem_erase.mpr ⟨by simp, Finset.mem_antidiagonal.mpr (Nat.add_zero (n + 1))⟩
  change ∑ ij ∈ Finset.antidiagonal (n + 1), f ij -
      (cotensorCoalgRetraction K S M).idem.toLinearMap.lTensor _
        (∑ ij ∈ Finset.antidiagonal (n + 1), f ij) -
      (cotensorCoalgRetraction K S M).idem.toLinearMap.rTensor _
        (∑ ij ∈ Finset.antidiagonal (n + 1), f ij) = _
  rw [hL, hR, ← Finset.add_sum_erase _ f hmem0, ← Finset.add_sum_erase _ f hmem1]; abel

private lemma cotensorIterReducedComul_incl_succ :
    ∀ (k n : ℕ), n < k →
      (cotensorReducedComul K S M).iteratedComul k ∘ₗ cotensorIncl K S M (n + 1) = 0 := by
  intro k; induction k with
  | zero => intro n hn; omega
  | succ k ih =>
    intro n hn; cases n with
    | zero =>
      ext x
      rw [LinearMap.comp_apply, LinearMap.iteratedComul_succ, LinearMap.comp_apply,
        LinearMap.comp_apply, cotensorReducedComul_incl_succ,
        show ((Finset.antidiagonal 1).erase (0, 1)).erase (1, 0) = ∅ by decide,
        Finset.sum_empty, map_zero, map_zero, LinearMap.zero_apply]
    | succ n =>
      ext x
      rw [LinearMap.comp_apply, LinearMap.iteratedComul_succ, LinearMap.comp_apply,
        LinearMap.comp_apply, cotensorReducedComul_incl_succ, map_sum, map_sum,
        LinearMap.zero_apply]
      refine Finset.sum_eq_zero fun ⟨i, j⟩ hij ↦ ?_
      have hij' := Finset.mem_erase.mp hij
      have h0j : (i, j) ≠ (0, n + 2) := (Finset.mem_erase.mp hij'.2).1
      have hij_sum : i + j = n + 2 := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hij'.2).2
      have hj0 : j ≠ 0 := fun h ↦ hij'.1 (Prod.ext (by omega) h)
      obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (fun h ↦ h0j (Prod.ext h (by omega)))
      simp only [hij_sum, ↓reduceDIte]
      rw [← LinearMap.comp_apply (_root_.TensorProduct.map _ _), ← _root_.TensorProduct.map_comp,
        ih i' (by omega), _root_.TensorProduct.map_zero_left, LinearMap.zero_apply, map_zero]

/-- For every `n ≥ 0` and `x : cotensorPower K S M (n + 1)`,
`(cotensorReducedComul K S M).iteratedComul (n + 1)` annihilates `cotensorIncl K S M (n + 1) x`. -/
theorem iteratedComul_cotensorReducedComul_cotensorIncl_succ (n : ℕ)
    (x : cotensorPower K S M (n + 1)) :
    (cotensorReducedComul K S M).iteratedComul (n + 1) (cotensorIncl K S M (n + 1) x) = 0 :=
  LinearMap.congr_fun (cotensorIterReducedComul_incl_succ (n + 1) n (Nat.lt_succ_self n)) x

/-- The canonical coalgebra retraction `cotensorRetract` on `CotensorCoalgebra K S M` is
conilpotent. -/
theorem cotensorRetract_isConilpotent : (cotensorCoalgRetraction K S M).IsConilpotent := by
  rw [(cotensorCoalgRetraction K S M).isConilpotent_iff]
  intro x hx
  have hx0 : cotensorProj K S M 0 x = 0 := by
    apply (cotensorPowerZeroEquiv K S M).injective; rw [map_zero, ← cotensorRetract_apply]; exact hx
  obtain ⟨N, hN⟩ := cotensorProj_support_finite x; refine ⟨N + 1, ?_⟩
  change (cotensorReducedComul K S M).iteratedComul (N + 1) x = 0
  rw [cotensorCoalgebra_eq_sum_cotensorIncl x hN, map_sum]
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  cases n with
  | zero => rw [hx0, map_zero, map_zero]
  | succ n =>
    have hlt := Finset.mem_range.mp hn
    exact LinearMap.congr_fun (cotensorIterReducedComul_incl_succ (N + 1) n (by omega)) _

end CotensorConilpotent

/-! ### 4. The Nichols–Radford universal property of `CotensorCoalgebra` -/

section NicholsRadford

variable {K : Type u} {S₀ : Type w₁} {S : Type v} {M : Type w} {C : Type z}
  [Field K] [AddCommGroup S₀] [Module K S₀] [Coalgebra K S₀]
  [AddCommGroup S] [Module K S] [Coalgebra K S]
  [AddCommGroup M] [Module K M] [LeftComodule K S M] [TauCeti.Comodule K S M] [Bicomodule K S S M]
  [AddCommGroup C] [Module K C] [Coalgebra K C]

private lemma rTensor_inj {A B N : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B]
    [Module K B] [AddCommMonoid N] [Module K N] (f : A →ₗ[K] B) (hf : Function.Injective f) :
    Function.Injective (f.rTensor N) := by
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  exact Function.LeftInverse.injective (g := g.rTensor N) fun t ↦ by
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hg, LinearMap.rTensor_id,
      LinearMap.id_apply]

private lemma lTensor_inj {A B N : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B]
    [Module K B] [AddCommMonoid N] [Module K N] (f : A →ₗ[K] B) (hf : Function.Injective f) :
    Function.Injective (f.lTensor N) := by
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  exact Function.LeftInverse.injective (g := g.lTensor N) fun t ↦ by
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hg, LinearMap.lTensor_id,
      LinearMap.id_apply]

private lemma map_reducedComul_eq_map_comul {N : Type*} [AddCommGroup N] [Module K N]
    (r : CoalgRetraction K C S₀) {f : C →ₗ[K] M} {g : C →ₗ[K] N}
    (hf0 : ∀ s : S₀, f (r.ι s) = 0) (hg0 : ∀ s : S₀, g (r.ι s) = 0) (c : C) :
    _root_.TensorProduct.map f g (r.reducedComul c) =
      _root_.TensorProduct.map f g (Coalgebra.comul c) := by
  have hL : _root_.TensorProduct.map f g (r.idem.toLinearMap.lTensor C (Coalgebra.comul c)) = 0 :=
    LinearMap.congr_fun (_root_.TensorProduct.ext' fun a b ↦ by simp [hg0] :
      _root_.TensorProduct.map f g ∘ₗ r.idem.toLinearMap.lTensor C = 0) (Coalgebra.comul c)
  have hR : _root_.TensorProduct.map f g (r.idem.toLinearMap.rTensor C (Coalgebra.comul c)) = 0 :=
    LinearMap.congr_fun (_root_.TensorProduct.ext' fun a b ↦ by simp [hf0] :
      _root_.TensorProduct.map f g ∘ₗ r.idem.toLinearMap.rTensor C = 0) (Coalgebra.comul c)
  rw [r.reducedComul_apply, map_sub, map_sub, hL, hR, sub_zero, sub_zero]

omit [LeftComodule K S M] [Bicomodule K S S M] in
private lemma mem_cotensorProduct_of_comp_maps {N : Type*} [AddCommGroup N] [Module K N]
    [LeftComodule K S N] (r : CoalgRetraction K C S₀) (φ : S₀ →ₗc[K] S)
    {f : C →ₗ[K] M} {g : C →ₗ[K] N}
    (hfr : TauCeti.Comodule.coact (R := K) (C := S) ∘ₗ f =
      _root_.TensorProduct.map f φ.toLinearMap ∘ₗ r.rightCoact)
    (hgl : LeftComodule.lcoact (R := K) (C := S) ∘ₗ g =
      _root_.TensorProduct.map φ.toLinearMap g ∘ₗ r.leftCoact) (c : C) :
    _root_.TensorProduct.map f g (Coalgebra.comul c) ∈ cotensorProduct K S M N := by
  rw [mem_cotensorProduct_iff]
  have hLcomp :
      _root_.TensorProduct.map f (_root_.TensorProduct.map (φ.toLinearMap ∘ₗ r.δ.toLinearMap) g) ∘ₗ
          (_root_.TensorProduct.assoc K C C C).toLinearMap ∘ₗ
          (Coalgebra.comul (R := K) (A := C)).rTensor C =
        (_root_.TensorProduct.assoc K M S N).toLinearMap ∘ₗ
          (TauCeti.Comodule.coact (R := K) (C := S) (M := M)).rTensor N ∘ₗ
          _root_.TensorProduct.map f g := by
    apply _root_.TensorProduct.ext'; intro a b
    have ha := LinearMap.congr_fun hfr a
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.rTensor_tmul,
      _root_.TensorProduct.map_tmul] at ha ⊢
    rw [ha, r.rightCoact_def, LinearMap.comp_apply]
    let ra := Coalgebra.Repr.arbitrary K a
    rw [← ra.eq]; simp [_root_.TensorProduct.sum_tmul, map_sum, LinearMap.lTensor_tmul]
  have hRcomp :
      _root_.TensorProduct.map f (_root_.TensorProduct.map (φ.toLinearMap ∘ₗ r.δ.toLinearMap) g) ∘ₗ
          (Coalgebra.comul (R := K) (A := C)).lTensor C =
        (LeftComodule.lcoact (R := K) (C := S) (M := N)).lTensor M ∘ₗ
          _root_.TensorProduct.map f g := by
    apply _root_.TensorProduct.ext'; intro a b
    have hb := LinearMap.congr_fun hgl b
    simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, _root_.TensorProduct.map_tmul] at hb ⊢
    rw [hb, r.leftCoact_def, LinearMap.comp_apply]
    let rb := Coalgebra.Repr.arbitrary K b
    rw [← rb.eq]; simp [LinearMap.rTensor_tmul, map_sum, _root_.TensorProduct.map_tmul]
  have h2 := congrArg (_root_.TensorProduct.map f
    (_root_.TensorProduct.map (φ.toLinearMap ∘ₗ r.δ.toLinearMap) g))
    (Coalgebra.coassoc_apply (R := K) c)
  have hL := LinearMap.congr_fun hLcomp (Coalgebra.comul c)
  have hR := LinearMap.congr_fun hRcomp (Coalgebra.comul c)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hL hR
  have happ := congrArg (_root_.TensorProduct.assoc K M S N).symm (hL.symm.trans (h2.trans hR))
  rwa [LinearEquiv.symm_apply_apply] at happ

private def BicolinearOnCoideal (r : CoalgRetraction K C S₀) (φ : S₀ →ₗc[K] S)
    {N : Type*} [AddCommGroup N] [Module K N] [LeftComodule K S N] [TauCeti.Comodule K S N]
    (F : C →ₗ[K] N) : Prop :=
  (∀ s : S₀, F (r.ι s) = 0) ∧
  (LeftComodule.lcoact (R := K) (C := S) ∘ₗ F =
    _root_.TensorProduct.map φ.toLinearMap F ∘ₗ r.leftCoact) ∧
  (TauCeti.Comodule.coact (R := K) (C := S) ∘ₗ F =
    _root_.TensorProduct.map F φ.toLinearMap ∘ₗ r.rightCoact)

section LiftHelpers

variable (r : CoalgRetraction K C S₀) (φ : S₀ →ₗc[K] S) (f : C →ₗ[K] M)
  (hf0 : ∀ s : S₀, f (r.ι s) = 0)
  (hfl : LeftComodule.lcoact (R := K) (C := S) ∘ₗ f =
    _root_.TensorProduct.map φ.toLinearMap f ∘ₗ r.leftCoact)
  (hfr : TauCeti.Comodule.coact (R := K) (C := S) ∘ₗ f =
    _root_.TensorProduct.map f φ.toLinearMap ∘ₗ r.rightCoact)

private noncomputable def posLiftComp :
    ∀ n : ℕ, { F : C →ₗ[K] cotensorPower K S M (n + 1) // BicolinearOnCoideal r φ F }
  | 0 =>
    let F : C →ₗ[K] cotensorPower K S M 1 := (cotensorPowerOneEquiv K S M).symm.toLinearMap ∘ₗ f
    have hFl : LeftComodule.lcoact (R := K) (C := S) ∘ₗ F =
        _root_.TensorProduct.map φ.toLinearMap F ∘ₗ r.leftCoact := by
      ext c; simp only [F, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        ← cotensorPowerOneEquiv_symm_lcoact]
      have hfc := LinearMap.congr_fun hfl c; simp only [LinearMap.comp_apply] at hfc
      rw [hfc, ← LinearMap.comp_apply, LinearMap.lTensor_comp_map]
    have hFr : TauCeti.Comodule.coact (R := K) (C := S) ∘ₗ F =
        _root_.TensorProduct.map F φ.toLinearMap ∘ₗ r.rightCoact := by
      ext c; simp only [F, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        ← cotensorPowerOneEquiv_symm_coact]
      have hfc := LinearMap.congr_fun hfr c; simp only [LinearMap.comp_apply] at hfc
      rw [hfc, ← LinearMap.comp_apply, LinearMap.rTensor_comp_map]
    ⟨F, fun s ↦ by simp [F, hf0 s], hFl, hFr⟩
  | n + 1 =>
    let prev := posLiftComp n
    let T : C →ₗ[K] cotensorProduct K S M (cotensorPower K S M (n + 1)) :=
      (_root_.TensorProduct.map f prev.val ∘ₗ r.reducedComul).codRestrict
        (cotensorProduct K S M (cotensorPower K S M (n + 1))) fun c ↦ by
          rw [LinearMap.comp_apply, map_reducedComul_eq_map_comul r hf0 prev.property.1]
          exact mem_cotensorProduct_of_comp_maps r φ hfr prev.property.2.1 c
    let F : C →ₗ[K] cotensorPower K S M (n + 2) :=
      (cotensorPowerSuccEquiv K S M (n + 1)).symm.toLinearMap ∘ₗ T
    have hTcoe : ∀ c : C, (T c : M ⊗[K] cotensorPower K S M (n + 1)) =
        _root_.TensorProduct.map f prev.val (Coalgebra.comul c) := fun c ↦
      map_reducedComul_eq_map_comul r hf0 prev.property.1 c
    have hF0 : ∀ s : S₀, F (r.ι s) = 0 := fun s ↦ by
      apply (cotensorPowerSuccEquiv K S M (n + 1)).injective; rw [map_zero]; apply Subtype.ext
      change ((cotensorPowerSuccEquiv K S M (n + 1))
          ((cotensorPowerSuccEquiv K S M (n + 1)).symm (T (r.ι s)))).val = 0
      rw [(cotensorPowerSuccEquiv K S M (n + 1)).apply_symm_apply, hTcoe, coalgHom_comul,
        ← LinearMap.comp_apply, ← _root_.TensorProduct.map_comp,
        show f ∘ₗ r.ι.toLinearMap = 0 from LinearMap.ext hf0,
        _root_.TensorProduct.map_zero_left, LinearMap.zero_apply]
    have hFl : LeftComodule.lcoact (R := K) (C := S) ∘ₗ F =
        _root_.TensorProduct.map φ.toLinearMap F ∘ₗ r.leftCoact := by
      ext c
      change LeftComodule.lcoact (R := K) (C := S)
          ((cotensorPowerSuccEquiv K S M (n + 1)).symm (T c)) =
        _root_.TensorProduct.map φ.toLinearMap
          ((cotensorPowerSuccEquiv K S M (n + 1)).symm.toLinearMap ∘ₗ T) (r.leftCoact c)
      have hmap : _root_.TensorProduct.map φ.toLinearMap
          ((cotensorPowerSuccEquiv K S M (n + 1)).symm.toLinearMap ∘ₗ T) (r.leftCoact c) =
          (cotensorPowerSuccEquiv K S M (n + 1)).symm.toLinearMap.lTensor S
            (_root_.TensorProduct.map φ.toLinearMap T (r.leftCoact c)) := by
        rw [← LinearMap.comp_apply
          ((cotensorPowerSuccEquiv K S M (n + 1)).symm.toLinearMap.lTensor S),
          LinearMap.lTensor_comp_map]
      rw [← cotensorPowerSuccEquiv_symm_lcoact, hmap]
      congr 1; apply lTensor_inj (cotensorProduct K S M (cotensorPower K S M (n + 1))).subtype
        Subtype.val_injective
      have hL2 : _root_.TensorProduct.assoc K S M (cotensorPower K S M (n + 1))
          ((LeftComodule.lcoact (R := K) (C := S) (M := M)).rTensor
            (cotensorPower K S M (n + 1))
            (_root_.TensorProduct.map f prev.val (Coalgebra.comul c))) =
          _root_.TensorProduct.assoc K S M (cotensorPower K S M (n + 1))
            (_root_.TensorProduct.map (_root_.TensorProduct.map (φ.toLinearMap ∘ₗ
              r.δ.toLinearMap) f ∘ₗ Coalgebra.comul) prev.val (Coalgebra.comul c)) := by
        rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_map, hfl, r.leftCoact_def,
          ← LinearMap.comp_assoc, show _root_.TensorProduct.map φ.toLinearMap f ∘ₗ
            r.δ.toLinearMap.rTensor C = _root_.TensorProduct.map (φ.toLinearMap ∘ₗ
              r.δ.toLinearMap) f from _root_.TensorProduct.ext' fun _ _ ↦ rfl]
      have hR1 : (cotensorProduct K S M (cotensorPower K S M (n + 1))).subtype.lTensor S
          (_root_.TensorProduct.map φ.toLinearMap T (r.leftCoact c)) =
          _root_.TensorProduct.map (φ.toLinearMap ∘ₗ r.δ.toLinearMap)
            (_root_.TensorProduct.map f prev.val ∘ₗ Coalgebra.comul) (Coalgebra.comul c) := by
        rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_map, r.leftCoact_def,
          LinearMap.comp_apply, ← LinearMap.comp_apply _ (r.δ.toLinearMap.rTensor C)]
        have hm : _root_.TensorProduct.map φ.toLinearMap
            ((cotensorProduct K S M (cotensorPower K S M (n + 1))).subtype ∘ₗ T) ∘ₗ
              r.δ.toLinearMap.rTensor C =
            _root_.TensorProduct.map (φ.toLinearMap ∘ₗ r.δ.toLinearMap)
              (_root_.TensorProduct.map f prev.val ∘ₗ Coalgebra.comul) :=
          _root_.TensorProduct.ext' fun a b ↦ by simp [hTcoe]
        exact LinearMap.congr_fun hm (Coalgebra.comul c)
      rw [coe_lcoact_cotensorProduct, hTcoe, hL2, hR1,
        map_comul_assoc (φ.toLinearMap ∘ₗ r.δ.toLinearMap) f prev.val c]
    have hFr : TauCeti.Comodule.coact (R := K) (C := S) ∘ₗ F =
        _root_.TensorProduct.map F φ.toLinearMap ∘ₗ r.rightCoact := by
      ext c
      change TauCeti.Comodule.coact (R := K) (C := S)
          ((cotensorPowerSuccEquiv K S M (n + 1)).symm (T c)) =
        _root_.TensorProduct.map ((cotensorPowerSuccEquiv K S M (n + 1)).symm.toLinearMap ∘ₗ T)
          φ.toLinearMap (r.rightCoact c)
      have hmap : _root_.TensorProduct.map
            ((cotensorPowerSuccEquiv K S M (n + 1)).symm.toLinearMap ∘ₗ T) φ.toLinearMap
            (r.rightCoact c) =
          (cotensorPowerSuccEquiv K S M (n + 1)).symm.toLinearMap.rTensor S
            (_root_.TensorProduct.map T φ.toLinearMap (r.rightCoact c)) := by
        rw [← LinearMap.comp_apply
          ((cotensorPowerSuccEquiv K S M (n + 1)).symm.toLinearMap.rTensor S),
          LinearMap.rTensor_comp_map]
      rw [← cotensorPowerSuccEquiv_symm_coact, hmap]
      congr 1; apply rTensor_inj (cotensorProduct K S M (cotensorPower K S M (n + 1))).subtype
        Subtype.val_injective
      have hL2 : (_root_.TensorProduct.assoc K M (cotensorPower K S M (n + 1)) S).symm
          ((TauCeti.Comodule.coact (R := K) (C := S) (M := cotensorPower K S M (n + 1))).lTensor M
            (_root_.TensorProduct.map f prev.val (Coalgebra.comul c))) =
          (_root_.TensorProduct.assoc K M (cotensorPower K S M (n + 1)) S).symm
            (_root_.TensorProduct.map f (_root_.TensorProduct.map prev.val (φ.toLinearMap ∘ₗ
              r.δ.toLinearMap) ∘ₗ Coalgebra.comul) (Coalgebra.comul c)) := by
        rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_map, prev.property.2.2,
          r.rightCoact_def, ← LinearMap.comp_assoc,
          show _root_.TensorProduct.map prev.val φ.toLinearMap ∘ₗ r.δ.toLinearMap.lTensor C =
            _root_.TensorProduct.map prev.val (φ.toLinearMap ∘ₗ r.δ.toLinearMap) from
            _root_.TensorProduct.ext' fun _ _ ↦ rfl]
      have hR1 : (cotensorProduct K S M (cotensorPower K S M (n + 1))).subtype.rTensor S
          (_root_.TensorProduct.map T φ.toLinearMap (r.rightCoact c)) =
          _root_.TensorProduct.map (_root_.TensorProduct.map f prev.val ∘ₗ Coalgebra.comul)
            (φ.toLinearMap ∘ₗ r.δ.toLinearMap) (Coalgebra.comul c) := by
        rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_map, r.rightCoact_def,
          LinearMap.comp_apply, ← LinearMap.comp_apply _ (r.δ.toLinearMap.lTensor C)]
        have hm : _root_.TensorProduct.map
            ((cotensorProduct K S M (cotensorPower K S M (n + 1))).subtype ∘ₗ T) φ.toLinearMap ∘ₗ
              r.δ.toLinearMap.lTensor C =
            _root_.TensorProduct.map (_root_.TensorProduct.map f prev.val ∘ₗ Coalgebra.comul)
              (φ.toLinearMap ∘ₗ r.δ.toLinearMap) :=
          _root_.TensorProduct.ext' fun a b ↦ by simp [hTcoe]
        exact LinearMap.congr_fun hm (Coalgebra.comul c)
      rw [coe_coact_cotensorProduct, hTcoe, hL2, hR1,
        ← map_comul_assoc f prev.val (φ.toLinearMap ∘ₗ r.δ.toLinearMap) c,
        LinearEquiv.symm_apply_apply]
    ⟨F, hF0, hFl, hFr⟩

private noncomputable def liftComp : ∀ n : ℕ, C →ₗ[K] cotensorPower K S M n
  | 0 => (cotensorPowerZeroEquiv K S M).symm.toLinearMap ∘ₗ φ.toLinearMap ∘ₗ r.δ.toLinearMap
  | n + 1 => (posLiftComp r φ f hf0 hfl hfr n).val

private lemma liftComp_congr {a b : ℕ} (h : a = b) (c : C) :
    cotensorPowerCongr K S M h (liftComp r φ f hf0 hfl hfr a c) =
      liftComp r φ f hf0 hfl hfr b c := by
  subst h; exact cotensorPowerCongr_self (K := K) (S := S) (M := M) rfl _

private lemma liftComp_lcoact (n : ℕ) (c : C) :
    LeftComodule.lcoact (R := K) (C := S) (liftComp r φ f hf0 hfl hfr n c) =
      _root_.TensorProduct.map φ.toLinearMap (liftComp r φ f hf0 hfl hfr n) (r.leftCoact c) := by
  cases n with
  | zero =>
    change LeftComodule.lcoact (R := K) (C := S) ((cotensorPowerZeroEquiv K S M).symm (φ (r.δ c))) =
      _
    rw [← cotensorPowerZeroEquiv_symm_lcoact, coalgHom_comul φ (r.δ c), coalgHom_comul r.δ c,
      r.leftCoact_def, LinearMap.comp_apply]
    let rc := Coalgebra.Repr.arbitrary K c
    rw [← rc.eq]; simp [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]; rfl
  | succ n => exact LinearMap.congr_fun (posLiftComp r φ f hf0 hfl hfr n).property.2.1 c

private lemma liftComp_coact (n : ℕ) (c : C) :
    TauCeti.Comodule.coact (R := K) (C := S) (liftComp r φ f hf0 hfl hfr n c) =
      _root_.TensorProduct.map (liftComp r φ f hf0 hfl hfr n) φ.toLinearMap (r.rightCoact c) := by
  cases n with
  | zero =>
    change TauCeti.Comodule.coact (R := K) (C := S)
        ((cotensorPowerZeroEquiv K S M).symm (φ (r.δ c))) = _
    rw [← cotensorPowerZeroEquiv_symm_coact, coalgHom_comul φ (r.δ c), coalgHom_comul r.δ c,
      r.rightCoact_def, LinearMap.comp_apply]
    let rc := Coalgebra.Repr.arbitrary K c
    rw [← rc.eq]; simp [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]; rfl
  | succ n => exact LinearMap.congr_fun (posLiftComp r φ f hf0 hfl hfr n).property.2.2 c

private lemma posLiftComp_eq_zero_of_iterReducedComul_eq_zero :
    ∀ (n : ℕ) {x : r.coideal}, r.coidealReducedComul.iteratedComul n x = 0 →
      (posLiftComp r φ f hf0 hfl hfr n).val x.val = 0
  | 0, x, hx => by
    rw [LinearMap.iteratedComul_zero] at hx
    have hx0 : x = 0 :=
      (TauCeti.TensorPower.oneEquiv K r.coideal).symm.injective (hx.trans (map_zero _).symm)
    change (cotensorPowerOneEquiv K S M).symm (f x.val) = 0
    rw [hx0, ZeroMemClass.coe_zero, map_zero, map_zero]
  | n + 1, x, hiter => by
    apply (cotensorPowerSuccEquiv K S M (n + 1)).injective; rw [map_zero]; apply Subtype.ext
    change ((cotensorPowerSuccEquiv K S M (n + 1))
        ((cotensorPowerSuccEquiv K S M (n + 1)).symm _)).val = 0
    rw [(cotensorPowerSuccEquiv K S M (n + 1)).apply_symm_apply]
    change _root_.TensorProduct.map f (posLiftComp r φ f hf0 hfl hfr n).val
      (r.reducedComul x.val) = 0
    let I := r.coideal
    let t : I ⊗[K] I := r.coidealReducedComul x
    have ht : _root_.TensorProduct.map I.subtype I.subtype t = r.reducedComul x.val :=
      LinearMap.congr_fun r.map_subtype_coidealReducedComul x
    let g : I →ₗ[K] TensorPower K (n + 1) I := r.coidealReducedComul.iteratedComul n
    let h : I →ₗ[K] cotensorPower K S M (n + 1) :=
      (posLiftComp r φ f hf0 hfl hfr n).val ∘ₗ I.subtype
    have hker : LinearMap.ker g ≤ LinearMap.ker h := fun y hy ↦
      posLiftComp_eq_zero_of_iterReducedComul_eq_zero n hy
    let q : I →ₗ[K] I ⧸ LinearMap.ker g := Submodule.mkQ (LinearMap.ker g)
    let e : (I ⧸ LinearMap.ker g) →ₗ[K] TensorPower K (n + 1) I :=
      (LinearMap.range g).subtype ∘ₗ g.quotKerEquivRange.toLinearMap
    have hgt0 : g.lTensor I t = 0 := by
      have hcast := LinearMap.congr_fun
        (LinearMap.cast_comp_iteratedComul r.coidealReducedComul (Nat.add_comm 1 n)) x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hcast
      have h1n : r.coidealReducedComul.iteratedComul (0 + 1 + n) x = 0 :=
        (TensorPower.cast K I _).injective (hcast.trans (hiter.trans (map_zero _).symm))
      rw [LinearMap.iteratedComul_succ_add r.coassoc_coidealReducedComul 0 n,
        LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h1n
      have hmap0 : _root_.TensorProduct.map (r.coidealReducedComul.iteratedComul 0) g t = 0 :=
        (TensorPower.mulEquiv (R := K) (M := I) (n := 1) (m := n + 1)).injective
          (h1n.trans (map_zero _).symm)
      rw [LinearMap.iteratedComul_zero] at hmap0
      apply rTensor_inj (TauCeti.TensorPower.oneEquiv K I).symm.toLinearMap
        (TauCeti.TensorPower.oneEquiv K I).symm.injective
      rw [map_zero, ← LinearMap.comp_apply,
        show (TauCeti.TensorPower.oneEquiv K I).symm.toLinearMap.rTensor (TensorPower K (n + 1) I)
            ∘ₗ g.lTensor I = _root_.TensorProduct.map
              (TauCeti.TensorPower.oneEquiv K I).symm.toLinearMap g from
          _root_.TensorProduct.ext' fun _ _ ↦ rfl]
      exact hmap0
    have hqt : q.lTensor I t = 0 :=
      lTensor_inj e (Subtype.val_injective.comp g.quotKerEquivRange.injective) <| by
        rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
        exact hgt0.trans (map_zero _).symm
    have hht : h.lTensor I t = 0 := by
      rw [show h = (LinearMap.ker g).liftQ h hker ∘ₗ q from rfl, LinearMap.lTensor_comp,
        LinearMap.comp_apply, hqt, map_zero]
    rw [← ht, ← LinearMap.comp_apply, show _root_.TensorProduct.map f
      (posLiftComp r φ f hf0 hfl hfr n).val ∘ₗ _root_.TensorProduct.map I.subtype I.subtype =
      (f ∘ₗ I.subtype).rTensor (cotensorPower K S M (n + 1)) ∘ₗ h.lTensor I from
      _root_.TensorProduct.ext' fun _ _ ↦ rfl, LinearMap.comp_apply, hht, map_zero]

private lemma liftComp_eq_zero_of_ge (c : C) {N m : ℕ}
    (hN : r.coidealReducedComul.iteratedComul N (r.coidealProj c) = 0) (hm : N ≤ m) :
    liftComp r φ f hf0 hfl hfr (m + 1) c = 0 := by
  have hc_eq : (posLiftComp r φ f hf0 hfl hfr m).val c =
      (posLiftComp r φ f hf0 hfl hfr m).val (r.coidealProj c).val := by
    conv_lhs => rw [r.eq_ι_δ_add_coidealProj c]
    rw [map_add, (posLiftComp r φ f hf0 hfl hfr m).property.1, zero_add]
  change (posLiftComp r φ f hf0 hfl hfr m).val c = 0; rw [hc_eq]
  exact posLiftComp_eq_zero_of_iterReducedComul_eq_zero r φ f hf0 hfl hfr m
    (LinearMap.iteratedComul_eq_zero_of_le hN hm)

private lemma liftComp_succ_coe (n : ℕ) (c : C) :
    (cotensorPowerSuccEquiv K S M (n + 1) (liftComp r φ f hf0 hfl hfr (n + 2) c)).val =
      _root_.TensorProduct.map f (liftComp r φ f hf0 hfl hfr (n + 1)) (Coalgebra.comul c) := by
  change ((cotensorPowerSuccEquiv K S M (n + 1))
      ((cotensorPowerSuccEquiv K S M (n + 1)).symm _)).val = _
  rw [(cotensorPowerSuccEquiv K S M (n + 1)).apply_symm_apply]
  exact map_reducedComul_eq_map_comul r hf0 (posLiftComp r φ f hf0 hfl hfr n).property.1 c

private lemma liftComp_split : ∀ (i j : ℕ) (c : C),
    cotensorSplit K S M i j (liftComp r φ f hf0 hfl hfr (i + j) c) =
      _root_.TensorProduct.map (liftComp r φ f hf0 hfl hfr i) (liftComp r φ f hf0 hfl hfr j)
        (Coalgebra.comul c)
  | 0, j, c => by
    rw [cotensorSplit_zero, liftComp_congr r φ f hf0 hfl hfr (Nat.zero_add j) c,
      liftComp_lcoact r φ f hf0 hfl hfr j c, r.leftCoact_def, LinearMap.comp_apply]
    exact LinearMap.congr_fun (_root_.TensorProduct.ext' fun _ _ ↦ rfl :
      (cotensorPowerZeroEquiv K S M).symm.toLinearMap.rTensor (cotensorPower K S M j) ∘ₗ
        _root_.TensorProduct.map φ.toLinearMap (liftComp r φ f hf0 hfl hfr j) ∘ₗ
        r.δ.toLinearMap.rTensor C =
      _root_.TensorProduct.map (liftComp r φ f hf0 hfl hfr 0) (liftComp r φ f hf0 hfl hfr j))
      (Coalgebra.comul c)
  | i + 1, 0, c => by
    rw [cotensorSplit_succ_zero, liftComp_coact r φ f hf0 hfl hfr (i + 1) c,
      r.rightCoact_def, LinearMap.comp_apply]
    exact LinearMap.congr_fun (_root_.TensorProduct.ext' fun _ _ ↦ rfl :
      (cotensorPowerZeroEquiv K S M).symm.toLinearMap.lTensor (cotensorPower K S M (i + 1)) ∘ₗ
        _root_.TensorProduct.map (liftComp r φ f hf0 hfl hfr (i + 1)) φ.toLinearMap ∘ₗ
        r.δ.toLinearMap.lTensor C =
      _root_.TensorProduct.map (liftComp r φ f hf0 hfl hfr (i + 1)) (liftComp r φ f hf0 hfl hfr 0))
      (Coalgebra.comul c)
  | 1, j + 1, c => by
    apply rTensor_inj (cotensorPowerOneEquiv K S M).toLinearMap
      (cotensorPowerOneEquiv K S M).injective
    rw [cotensorSplit_one_succ, liftComp_congr r φ f hf0 hfl hfr (Nat.add_comm 1 (j + 1)) c,
      liftComp_succ_coe]
    have hR : (cotensorPowerOneEquiv K S M).toLinearMap.rTensor (cotensorPower K S M (j + 1)) ∘ₗ
        _root_.TensorProduct.map (liftComp r φ f hf0 hfl hfr 1)
          (liftComp r φ f hf0 hfl hfr (j + 1)) =
        _root_.TensorProduct.map f (liftComp r φ f hf0 hfl hfr (j + 1)) :=
      _root_.TensorProduct.ext' fun a b ↦ by
        change (cotensorPowerOneEquiv K S M) ((cotensorPowerOneEquiv K S M).symm (f a)) ⊗ₜ[K] _ = _
        rw [(cotensorPowerOneEquiv K S M).apply_symm_apply]; rfl
    exact (LinearMap.congr_fun hR (Coalgebra.comul c)).symm
  | i + 2, j + 1, c => by
    let ιL : cotensorPower K S M (i + 2) →ₗ[K] M ⊗[K] cotensorPower K S M (i + 1) :=
      (cotensorProduct K S M (cotensorPower K S M (i + 1))).subtype ∘ₗ
        (cotensorPowerSuccEquiv K S M (i + 1)).toLinearMap
    apply rTensor_inj ιL
      (Subtype.val_injective.comp (cotensorPowerSuccEquiv K S M (i + 1)).injective)
    have hL : ιL.rTensor (cotensorPower K S M (j + 1))
        (cotensorSplit K S M (i + 2) (j + 1) (liftComp r φ f hf0 hfl hfr (i + 2 + (j + 1)) c)) =
        (_root_.TensorProduct.assoc K M (cotensorPower K S M (i + 1))
          (cotensorPower K S M (j + 1))).symm
          ((cotensorSplit K S M (i + 1) (j + 1)).lTensor M
            (_root_.TensorProduct.map f (liftComp r φ f hf0 hfl hfr (i + 1 + (j + 1)))
              (Coalgebra.comul c))) := by
      rw [cotensorSplit_succ_succ (i + 1) j,
        liftComp_congr r φ f hf0 hfl hfr (Nat.succ_add (i + 1) (j + 1)) c]
      congr 2; exact liftComp_succ_coe r φ f hf0 hfl hfr (i + 1 + j) c
    have hIH : (cotensorSplit K S M (i + 1) (j + 1)).lTensor M ∘ₗ
        _root_.TensorProduct.map f (liftComp r φ f hf0 hfl hfr (i + 1 + (j + 1))) =
        _root_.TensorProduct.map f
          (_root_.TensorProduct.map (liftComp r φ f hf0 hfl hfr (i + 1))
            (liftComp r φ f hf0 hfl hfr (j + 1)) ∘ₗ Coalgebra.comul) :=
      _root_.TensorProduct.ext' fun a b ↦ by simp [liftComp_split (i + 1) (j + 1) b]
    have hcompL : ιL.rTensor (cotensorPower K S M (j + 1)) ∘ₗ
        _root_.TensorProduct.map (liftComp r φ f hf0 hfl hfr (i + 2))
          (liftComp r φ f hf0 hfl hfr (j + 1)) =
        _root_.TensorProduct.map (_root_.TensorProduct.map f (liftComp r φ f hf0 hfl hfr (i + 1))
          ∘ₗ Coalgebra.comul) (liftComp r φ f hf0 hfl hfr (j + 1)) :=
      _root_.TensorProduct.ext' fun a b ↦ by simp [ιL, liftComp_succ_coe r φ f hf0 hfl hfr i a]
    rw [hL, ← LinearMap.comp_apply ((cotensorSplit K S M (i + 1) (j + 1)).lTensor M), hIH]
    change (_root_.TensorProduct.assoc K M (cotensorPower K S M (i + 1))
        (cotensorPower K S M (j + 1))).symm _ =
      (ιL.rTensor (cotensorPower K S M (j + 1)) ∘ₗ
        _root_.TensorProduct.map (liftComp r φ f hf0 hfl hfr (i + 2))
          (liftComp r φ f hf0 hfl hfr (j + 1))) (Coalgebra.comul c)
    rw [hcompL, LinearEquiv.symm_apply_eq]
    exact (map_comul_assoc f (liftComp r φ f hf0 hfl hfr (i + 1))
      (liftComp r φ f hf0 hfl hfr (j + 1)) c).symm

private lemma evalLift_proj (hr : r.IsConilpotent) (c : C) (m : ℕ) :
    cotensorProj K S M m (∑ n ∈ Finset.range
        (Classical.choose (LinearMap.isConilpotent_iff.mp hr (r.coidealProj c)) + 1),
        cotensorIncl K S M n (liftComp r φ f hf0 hfl hfr n c)) =
      liftComp r φ f hf0 hfl hfr m c := by
  set N := Classical.choose (LinearMap.isConilpotent_iff.mp hr (r.coidealProj c))
  have hN : r.coidealReducedComul.iteratedComul N (r.coidealProj c) = 0 :=
    Classical.choose_spec (LinearMap.isConilpotent_iff.mp hr (r.coidealProj c))
  rw [map_sum]
  by_cases hm : m < N + 1
  · rw [Finset.sum_eq_single m]
    · exact cotensorProj_cotensorIncl_self m _
    · intro n _ hnm; exact cotensorProj_cotensorIncl_of_ne hnm _
    · intro hnot; exact absurd (Finset.mem_range.mpr hm) hnot
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [liftComp_eq_zero_of_ge r φ f hf0 hfl hfr c hN (by omega)]
    exact Finset.sum_eq_zero fun n hn ↦ cotensorProj_cotensorIncl_of_ne
      (by have hlt := Finset.mem_range.mp hn; omega) _

end LiftHelpers

/-- Nichols–Radford universal property of `CotensorCoalgebra K S M`: given a conilpotent coalgebra
retraction `r : CoalgRetraction K C S₀`, a coalgebra homomorphism `φ : S₀ →ₗc[K] S`, and a
`K`-linear map `f : C →ₗ[K] M` vanishing on `r.ι` and intertwining `r.leftCoact` / `r.rightCoact`
via `φ` with the `(S, S)`-bicomodule coactions on `M`, `cotensorLift` is the induced coalgebra
homomorphism `C →ₗc[K] CotensorCoalgebra K S M`. -/
noncomputable def cotensorLift (r : CoalgRetraction K C S₀) (hr : r.IsConilpotent)
    (φ : S₀ →ₗc[K] S) (f : C →ₗ[K] M) (hf0 : ∀ s : S₀, f (r.ι s) = 0)
    (hfl : LeftComodule.lcoact (R := K) (C := S) ∘ₗ f =
      _root_.TensorProduct.map φ.toLinearMap f ∘ₗ r.leftCoact)
    (hfr : TauCeti.Comodule.coact (R := K) (C := S) ∘ₗ f =
      _root_.TensorProduct.map f φ.toLinearMap ∘ₗ r.rightCoact) :
    C →ₗc[K] CotensorCoalgebra K S M :=
  let eval : C → CotensorCoalgebra K S M := fun c ↦
    ∑ n ∈ Finset.range
        (Classical.choose (LinearMap.isConilpotent_iff.mp hr (r.coidealProj c)) + 1),
      cotensorIncl K S M n (liftComp r φ f hf0 hfl hfr n c)
  have heval_proj : ∀ (c : C) (m : ℕ),
      cotensorProj K S M m (eval c) = liftComp r φ f hf0 hfl hfr m c :=
    evalLift_proj r φ f hf0 hfl hfr hr
  let toLin : C →ₗ[K] CotensorCoalgebra K S M :=
    { toFun := eval
      map_add' := fun x y ↦ cotensorProj_ext fun m ↦ by simp [heval_proj]
      map_smul' := fun r' x ↦ cotensorProj_ext fun m ↦ by simp [heval_proj] }
  { toLinearMap := toLin
    counit_comp := by
      ext c; change Coalgebra.counit (R := K) (eval c) = Coalgebra.counit (R := K) c
      dsimp only [eval]
      set N := Classical.choose (LinearMap.isConilpotent_iff.mp hr (r.coidealProj c))
      rw [map_sum, Finset.sum_eq_single 0]
      · rw [cotensorCounit_cotensorIncl_zero]
        change Coalgebra.counit (R := K)
            (cotensorPowerZeroEquiv K S M ((cotensorPowerZeroEquiv K S M).symm (φ (r.δ c)))) = _
        rw [LinearEquiv.apply_symm_apply, coalgHom_counit φ (r.δ c), coalgHom_counit r.δ c]
      · intro n _ hn0; obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
        exact cotensorCounit_cotensorIncl_succ k _
      · exact fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.zero_lt_succ N)) hnot
    map_comp_comul := by
      ext c; change (_root_.TensorProduct.map toLin toLin) (Coalgebra.comul (R := K) c) =
        Coalgebra.comul (R := K) (eval c)
      apply cotensorTensor_ext; intro i j
      rw [cotensorTensorProj_comul, heval_proj, liftComp_split, cotensorTensorProj_def,
        ← LinearMap.comp_apply, ← _root_.TensorProduct.map_comp,
        show cotensorProj K S M i ∘ₗ toLin = liftComp r φ f hf0 hfl hfr i from
          LinearMap.ext (heval_proj · i),
        show cotensorProj K S M j ∘ₗ toLin = liftComp r φ f hf0 hfl hfr j from
          LinearMap.ext (heval_proj · j)] }

private lemma cotensorProj_cotensorLift (r : CoalgRetraction K C S₀) (hr : r.IsConilpotent)
    (φ : S₀ →ₗc[K] S) (f : C →ₗ[K] M) (hf0 : ∀ s : S₀, f (r.ι s) = 0)
    (hfl : LeftComodule.lcoact (R := K) (C := S) ∘ₗ f =
      _root_.TensorProduct.map φ.toLinearMap f ∘ₗ r.leftCoact)
    (hfr : TauCeti.Comodule.coact (R := K) (C := S) ∘ₗ f =
      _root_.TensorProduct.map f φ.toLinearMap ∘ₗ r.rightCoact) (m : ℕ) (c : C) :
    cotensorProj K S M m (cotensorLift r hr φ f hf0 hfl hfr c) = liftComp r φ f hf0 hfl hfr m c :=
  evalLift_proj r φ f hf0 hfl hfr hr c m

/-- Retraction compatibility of `cotensorLift`: `cotensorRetract ∘ cotensorLift = φ ∘ r.δ`. -/
@[simp] theorem cotensorLift_retract (r : CoalgRetraction K C S₀) (hr : r.IsConilpotent)
    (φ : S₀ →ₗc[K] S) (f : C →ₗ[K] M) (hf0 : ∀ s : S₀, f (r.ι s) = 0)
    (hfl : LeftComodule.lcoact (R := K) (C := S) ∘ₗ f =
      _root_.TensorProduct.map φ.toLinearMap f ∘ₗ r.leftCoact)
    (hfr : TauCeti.Comodule.coact (R := K) (C := S) ∘ₗ f =
      _root_.TensorProduct.map f φ.toLinearMap ∘ₗ r.rightCoact) :
    (cotensorRetract K S M).comp (cotensorLift r hr φ f hf0 hfl hfr) = φ.comp r.δ := by
  ext c; simp [cotensorRetract_apply, cotensorProj_cotensorLift, liftComp]

/-- On the retracted subcoalgebra `r.ι`, `cotensorLift` factors as `cotensorInclZero ∘ φ`. -/
@[simp] theorem cotensorLift_comp_inclZero (r : CoalgRetraction K C S₀) (hr : r.IsConilpotent)
    (φ : S₀ →ₗc[K] S) (f : C →ₗ[K] M) (hf0 : ∀ s : S₀, f (r.ι s) = 0)
    (hfl : LeftComodule.lcoact (R := K) (C := S) ∘ₗ f =
      _root_.TensorProduct.map φ.toLinearMap f ∘ₗ r.leftCoact)
    (hfr : TauCeti.Comodule.coact (R := K) (C := S) ∘ₗ f =
      _root_.TensorProduct.map f φ.toLinearMap ∘ₗ r.rightCoact) :
    (cotensorLift r hr φ f hf0 hfl hfr).comp r.ι = (cotensorInclZero K S M).comp φ := by
  apply CoalgHom.ext; intro s; apply cotensorProj_ext; intro m
  change cotensorProj K S M m (cotensorLift r hr φ f hf0 hfl hfr (r.ι s)) =
    cotensorProj K S M m (cotensorInclZero K S M (φ s))
  rw [cotensorProj_cotensorLift, cotensorInclZero_apply]
  cases m with
  | zero => rw [cotensorProj_cotensorIncl_self]; simp [liftComp]
  | succ m =>
    rw [cotensorProj_cotensorIncl_of_ne (Nat.succ_ne_zero m).symm]
    exact (posLiftComp r φ f hf0 hfl hfr m).property.1 s

/-- Degree-`1` projection compatibility of `cotensorLift`: `cotensorProjOne ∘ cotensorLift = f`. -/
@[simp] theorem cotensorLift_projOne (r : CoalgRetraction K C S₀) (hr : r.IsConilpotent)
    (φ : S₀ →ₗc[K] S) (f : C →ₗ[K] M) (hf0 : ∀ s : S₀, f (r.ι s) = 0)
    (hfl : LeftComodule.lcoact (R := K) (C := S) ∘ₗ f =
      _root_.TensorProduct.map φ.toLinearMap f ∘ₗ r.leftCoact)
    (hfr : TauCeti.Comodule.coact (R := K) (C := S) ∘ₗ f =
      _root_.TensorProduct.map f φ.toLinearMap ∘ₗ r.rightCoact) :
    cotensorProjOne K S M ∘ₗ
        (cotensorLift r hr φ f hf0 hfl hfr : C →ₗ[K] CotensorCoalgebra K S M) = f := by
  ext c; change cotensorProjOne K S M (cotensorLift r hr φ f hf0 hfl hfr c) = f c
  rw [cotensorProjOne_apply, cotensorProj_cotensorLift]
  exact (cotensorPowerOneEquiv K S M).apply_symm_apply (f c)

/-- `cotensorLift` intertwines `r.leftCoact` (pushed forward by `φ`) with `cotensorLeftCoact`. -/
theorem cotensorLift_lcoact (r : CoalgRetraction K C S₀) (hr : r.IsConilpotent)
    (φ : S₀ →ₗc[K] S) (f : C →ₗ[K] M) (hf0 : ∀ s : S₀, f (r.ι s) = 0)
    (hfl : LeftComodule.lcoact (R := K) (C := S) ∘ₗ f =
      _root_.TensorProduct.map φ.toLinearMap f ∘ₗ r.leftCoact)
    (hfr : TauCeti.Comodule.coact (R := K) (C := S) ∘ₗ f =
      _root_.TensorProduct.map f φ.toLinearMap ∘ₗ r.rightCoact) :
    cotensorLeftCoact K S M ∘ₗ (cotensorLift r hr φ f hf0 hfl hfr).toLinearMap =
      _root_.TensorProduct.map φ.toLinearMap (cotensorLift r hr φ f hf0 hfl hfr).toLinearMap ∘ₗ
        r.leftCoact := by
  ext c; simp only [cotensorLeftCoact_def, CoalgRetraction.leftCoact_def, LinearMap.comp_apply]
  have h1 := LinearMap.congr_fun (cotensorLift r hr φ f hf0 hfl hfr).map_comp_comul c
  simp only [LinearMap.comp_apply] at h1
  rw [← h1, ← LinearMap.comp_apply ((cotensorRetract K S M).toLinearMap.rTensor _),
    LinearMap.rTensor_comp_map, show (cotensorRetract K S M).toLinearMap ∘ₗ
      (cotensorLift r hr φ f hf0 hfl hfr).toLinearMap = φ.toLinearMap ∘ₗ r.δ.toLinearMap from
      LinearMap.ext fun x ↦ DFunLike.congr_fun (cotensorLift_retract r hr φ f hf0 hfl hfr) x]
  exact LinearMap.congr_fun (_root_.TensorProduct.ext' fun _ _ ↦ rfl :
    _root_.TensorProduct.map (φ.toLinearMap ∘ₗ r.δ.toLinearMap)
        (cotensorLift r hr φ f hf0 hfl hfr).toLinearMap =
      _root_.TensorProduct.map φ.toLinearMap (cotensorLift r hr φ f hf0 hfl hfr).toLinearMap ∘ₗ
        r.δ.toLinearMap.rTensor C) (Coalgebra.comul (R := K) c)

/-- `cotensorLift` intertwines `r.rightCoact` (pushed forward by `φ`) with `cotensorRightCoact`. -/
theorem cotensorLift_coact (r : CoalgRetraction K C S₀) (hr : r.IsConilpotent)
    (φ : S₀ →ₗc[K] S) (f : C →ₗ[K] M) (hf0 : ∀ s : S₀, f (r.ι s) = 0)
    (hfl : LeftComodule.lcoact (R := K) (C := S) ∘ₗ f =
      _root_.TensorProduct.map φ.toLinearMap f ∘ₗ r.leftCoact)
    (hfr : TauCeti.Comodule.coact (R := K) (C := S) ∘ₗ f =
      _root_.TensorProduct.map f φ.toLinearMap ∘ₗ r.rightCoact) :
    cotensorRightCoact K S M ∘ₗ (cotensorLift r hr φ f hf0 hfl hfr).toLinearMap =
      _root_.TensorProduct.map (cotensorLift r hr φ f hf0 hfl hfr).toLinearMap φ.toLinearMap ∘ₗ
        r.rightCoact := by
  ext c; simp only [cotensorRightCoact_def, CoalgRetraction.rightCoact_def, LinearMap.comp_apply]
  have h1 := LinearMap.congr_fun (cotensorLift r hr φ f hf0 hfl hfr).map_comp_comul c
  simp only [LinearMap.comp_apply] at h1
  rw [← h1, ← LinearMap.comp_apply ((cotensorRetract K S M).toLinearMap.lTensor _),
    LinearMap.lTensor_comp_map, show (cotensorRetract K S M).toLinearMap ∘ₗ
      (cotensorLift r hr φ f hf0 hfl hfr).toLinearMap = φ.toLinearMap ∘ₗ r.δ.toLinearMap from
      LinearMap.ext fun x ↦ DFunLike.congr_fun (cotensorLift_retract r hr φ f hf0 hfl hfr) x]
  exact LinearMap.congr_fun (_root_.TensorProduct.ext' fun _ _ ↦ rfl :
    _root_.TensorProduct.map (cotensorLift r hr φ f hf0 hfl hfr).toLinearMap
        (φ.toLinearMap ∘ₗ r.δ.toLinearMap) =
      _root_.TensorProduct.map (cotensorLift r hr φ f hf0 hfl hfr).toLinearMap φ.toLinearMap ∘ₗ
        r.δ.toLinearMap.lTensor C) (Coalgebra.comul (R := K) c)

/-- Uniqueness in the Nichols–Radford universal property: any coalgebra homomorphism
`F : C →ₗc[K] CotensorCoalgebra K S M` satisfying `cotensorRetract.comp F = φ.comp r.δ` and
`cotensorProjOne ∘ F = f` equals `cotensorLift`. -/
theorem cotensorLift_unique (r : CoalgRetraction K C S₀) (hr : r.IsConilpotent)
    (φ : S₀ →ₗc[K] S) (f : C →ₗ[K] M) (hf0 : ∀ s : S₀, f (r.ι s) = 0)
    (hfl : LeftComodule.lcoact (R := K) (C := S) ∘ₗ f =
      _root_.TensorProduct.map φ.toLinearMap f ∘ₗ r.leftCoact)
    (hfr : TauCeti.Comodule.coact (R := K) (C := S) ∘ₗ f =
      _root_.TensorProduct.map f φ.toLinearMap ∘ₗ r.rightCoact)
    (F : C →ₗc[K] CotensorCoalgebra K S M)
    (hret : (cotensorRetract K S M).comp F = φ.comp r.δ)
    (hproj : cotensorProjOne K S M ∘ₗ F.toLinearMap = f) :
    F = cotensorLift r hr φ f hf0 hfl hfr := by
  have h1 : cotensorProj K S M 1 ∘ₗ F.toLinearMap = liftComp r φ f hf0 hfl hfr 1 := by
    ext y; apply (cotensorPowerOneEquiv K S M).injective
    have hy := LinearMap.congr_fun hproj y
    rw [LinearMap.comp_apply, CoalgHom.toLinearMap_eq_ofClass, LinearMap.coe_ofClass,
      cotensorProjOne_apply] at hy
    exact hy.trans ((cotensorPowerOneEquiv K S M).apply_symm_apply (f y)).symm
  have hcomp : ∀ (m : ℕ) (x : C), cotensorProj K S M m (F x) = liftComp r φ f hf0 hfl hfr m x := by
    intro m; induction m with
    | zero =>
      intro x; apply (cotensorPowerZeroEquiv K S M).injective
      have h0 := DFunLike.congr_fun hret x; rw [CoalgHom.comp_apply, cotensorRetract_apply] at h0
      exact h0.trans ((cotensorPowerZeroEquiv K S M).apply_symm_apply (φ (r.δ x))).symm
    | succ m ih => cases m with
      | zero => exact LinearMap.congr_fun h1
      | succ m =>
        intro x; have hsub : ∀ {a b : ℕ} (hab : a = b) (z : CotensorCoalgebra K S M),
            cotensorPowerCongr K S M hab (cotensorProj K S M a z) = cotensorProj K S M b z := by
          intro a b hab z; subst hab; simp [cotensorPowerCongr_self]
        rw [← hsub (Nat.add_comm 1 (m + 1)) (F x),
          ← liftComp_congr r φ f hf0 hfl hfr (Nat.add_comm 1 (m + 1)) x]
        refine congrArg (cotensorPowerCongr K S M (Nat.add_comm 1 (m + 1))) ?_
        apply cotensorSplit_one_injective (K := K) (S := S) (M := M) (m + 1)
        rw [← cotensorTensorProj_comul, coalgHom_comul F x, cotensorTensorProj_def,
          ← LinearMap.comp_apply, ← _root_.TensorProduct.map_comp, h1,
          show cotensorProj K S M (m + 1) ∘ₗ F.toLinearMap =
            liftComp r φ f hf0 hfl hfr (m + 1) from LinearMap.ext ih]
        exact (liftComp_split r φ f hf0 hfl hfr 1 (m + 1) x).symm
  exact CoalgHom.ext fun c ↦ cotensorProj_ext fun n ↦
    (hcomp n c).trans (cotensorProj_cotensorLift r hr φ f hf0 hfl hfr n c).symm

end NicholsRadford

/-! ### 5. Rational non-vacuity witnesses -/

section Witnesses

/-- Non-degenerate rational witness over `S = Unit →₀ ℚ` with `M = ℚ` recovering the tensor
coalgebra over `ℚ`, exhibiting a nonzero primitive degree-`1` element. -/
theorem cotensorCoalgebra_unit_witness :
    let e : Unit →₀ ℚ := Finsupp.single () (1 : ℚ)
    let _ : LeftComodule ℚ (Unit →₀ ℚ) ℚ :=
      { lcoact := { toFun := fun r ↦ e ⊗ₜ[ℚ] r, map_add' := _root_.TensorProduct.tmul_add e
                    map_smul' := fun c r ↦ _root_.TensorProduct.tmul_smul (R := ℚ) c e r }
        lcoassoc := by ext; simp [e, Finsupp.comul_single]
        lcounit := by ext; simp [e] }
    let _ : TauCeti.Comodule ℚ (Unit →₀ ℚ) ℚ :=
      { coact := { toFun := fun r ↦ r ⊗ₜ[ℚ] e
                   map_add' := fun a b ↦ _root_.TensorProduct.add_tmul a b e
                   map_smul' := fun c r ↦ (_root_.TensorProduct.smul_tmul' (R := ℚ) c r e).symm }
        coassoc := by ext; simp [e, Finsupp.comul_single]
        lTensor_counit_comp_coact := by ext; simp [e] }
    let _ : Bicomodule ℚ (Unit →₀ ℚ) (Unit →₀ ℚ) ℚ :=
      { bicomodule_compat := by
          ext; change _root_.TensorProduct.assoc ℚ _ _ _ ((e ⊗ₜ[ℚ] 1) ⊗ₜ[ℚ] e) = e ⊗ₜ[ℚ] (1 ⊗ₜ[ℚ] e)
          rfl }
    ∃ x : CotensorCoalgebra ℚ (Unit →₀ ℚ) ℚ,
      x ≠ 0 ∧ x ∈ cotensorGrade ℚ (Unit →₀ ℚ) ℚ 1 ∧
      cotensorProjOne ℚ (Unit →₀ ℚ) ℚ x = (1 : ℚ) ∧
      Coalgebra.counit (R := ℚ) x = 0 ∧ cotensorReducedComul ℚ (Unit →₀ ℚ) ℚ x = 0 := by
  intro e _ _ _
  let x1 : cotensorPower ℚ (Unit →₀ ℚ) ℚ 1 := (cotensorPowerOneEquiv ℚ (Unit →₀ ℚ) ℚ).symm (1 : ℚ)
  have hx1_ne : cotensorIncl ℚ (Unit →₀ ℚ) ℚ 1 x1 ≠ 0 := fun h ↦ by
    have h2 := congrArg (cotensorPowerOneEquiv ℚ (Unit →₀ ℚ) ℚ)
      (cotensorIncl_injective 1 (h.trans (map_zero _).symm))
    simp [x1] at h2
  refine ⟨cotensorIncl ℚ (Unit →₀ ℚ) ℚ 1 x1, hx1_ne, cotensorIncl_mem_cotensorGrade 1 x1,
    by simp [x1], cotensorCounit_cotensorIncl_succ 0 x1, ?_⟩
  rw [cotensorReducedComul_incl_succ,
    show ((Finset.antidiagonal 1).erase (0, 1)).erase (1, 0) = ∅ by decide, Finset.sum_empty]

/-- Non-degenerate rational witness over `S = Fin 2 →₀ ℚ` with a genuine non-trivial
`(Fin 2 →₀ ℚ, Fin 2 →₀ ℚ)`-bicomodule `M = ℚ × ℚ` supported in off-diagonal bidegrees `(0, 1)`
and `(1, 0)`, exhibiting non-zero degree-`0`, degree-`1`, and degree-`2` elements. -/
theorem cotensorCoalgebra_finTwo_witness :
    let e0 : Fin 2 →₀ ℚ := Finsupp.single 0 (1 : ℚ)
    let e1 : Fin 2 →₀ ℚ := Finsupp.single 1 (1 : ℚ)
    let p0 : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) := LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.fst ℚ ℚ ℚ
    let p1 : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) := LinearMap.inr ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ
    let _ : LeftComodule ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) :=
      { lcoact := (_root_.TensorProduct.mk ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) e0) ∘ₗ p0 +
                  (_root_.TensorProduct.mk ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) e1) ∘ₗ p1
        lcoassoc := by
          have h00 : ((0 : ℚ), (0 : ℚ)) = 0 := rfl
          ext <;> simp [p0, p1, e0, e1, Finsupp.comul_single, h00]
        lcounit := by ext <;> simp [p0, p1, e0, e1] }
    let _ : TauCeti.Comodule ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) :=
      { coact := (_root_.TensorProduct.mk ℚ (ℚ × ℚ) (Fin 2 →₀ ℚ)).flip e1 ∘ₗ p0 +
                 (_root_.TensorProduct.mk ℚ (ℚ × ℚ) (Fin 2 →₀ ℚ)).flip e0 ∘ₗ p1
        coassoc := by
          have h00 : ((0 : ℚ), (0 : ℚ)) = 0 := rfl
          ext <;> simp [p0, p1, e0, e1, Finsupp.comul_single, h00]
        lTensor_counit_comp_coact := by
          have h00 : ((0 : ℚ), (0 : ℚ)) = 0 := rfl
          ext <;> simp [p0, p1, e0, e1, h00] }
    let _ : Bicomodule ℚ (Fin 2 →₀ ℚ) (Fin 2 →₀ ℚ) (ℚ × ℚ) :=
      { bicomodule_compat := by
          ext
          · change _root_.TensorProduct.assoc ℚ _ _ _
              ((e0 ⊗ₜ[ℚ] (1, 0) + e1 ⊗ₜ[ℚ] (0 : ℚ × ℚ)) ⊗ₜ[ℚ] e1 +
               (e0 ⊗ₜ[ℚ] (0 : ℚ × ℚ) + e1 ⊗ₜ[ℚ] (0 : ℚ × ℚ)) ⊗ₜ[ℚ] e0) =
              e0 ⊗ₜ[ℚ] ((1, 0) ⊗ₜ[ℚ] e1 + (0 : ℚ × ℚ) ⊗ₜ[ℚ] e0) +
              e1 ⊗ₜ[ℚ] ((0 : ℚ × ℚ) ⊗ₜ[ℚ] e1 + (0 : ℚ × ℚ) ⊗ₜ[ℚ] e0)
            simp [_root_.TensorProduct.assoc_tmul]
          · change _root_.TensorProduct.assoc ℚ _ _ _
              ((e0 ⊗ₜ[ℚ] (0 : ℚ × ℚ) + e1 ⊗ₜ[ℚ] (0 : ℚ × ℚ)) ⊗ₜ[ℚ] e1 +
               (e0 ⊗ₜ[ℚ] (0 : ℚ × ℚ) + e1 ⊗ₜ[ℚ] (0, 1)) ⊗ₜ[ℚ] e0) =
              e0 ⊗ₜ[ℚ] ((0 : ℚ × ℚ) ⊗ₜ[ℚ] e1 + (0 : ℚ × ℚ) ⊗ₜ[ℚ] e0) +
              e1 ⊗ₜ[ℚ] ((0 : ℚ × ℚ) ⊗ₜ[ℚ] e1 + (0, 1) ⊗ₜ[ℚ] e0)
            simp [_root_.TensorProduct.assoc_tmul] }
    IsPointed ℚ (CotensorCoalgebra ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ)) ∧
    ∃ x1 x2 : CotensorCoalgebra ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ),
      x1 ≠ 0 ∧ x2 ≠ 0 ∧ x1 ∈ cotensorGrade ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) 1 ∧
      x2 ∈ cotensorGrade ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) 2 ∧
      cotensorProjOne ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) x1 = (1, 0) ∧
      Coalgebra.comul (R := ℚ) x2 =
        cotensorInclZero ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) e0 ⊗ₜ[ℚ] x2 +
        x1 ⊗ₜ[ℚ] cotensorIncl ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) 1
          ((cotensorPowerOneEquiv ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ)).symm (0, 1)) +
        x2 ⊗ₜ[ℚ] cotensorInclZero ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) e0 := by
  intro e0 e1 p0 p1 _ _ _; refine ⟨isPointed_cotensorCoalgebra_finsupp (Fin 2) (ℚ × ℚ), ?_⟩
  let u : ℚ × ℚ := (1, 0); let v : ℚ × ℚ := (0, 1)
  let c1 := (cotensorPowerOneEquiv ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ)).symm u
  let q1 := (cotensorPowerOneEquiv ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ)).symm v
  have h1l : LeftComodule.lcoact (R := ℚ) (C := Fin 2 →₀ ℚ) u = e0 ⊗ₜ[ℚ] u := by
    change e0 ⊗ₜ[ℚ] (1, 0) + e1 ⊗ₜ[ℚ] (0 : ℚ × ℚ) = e0 ⊗ₜ[ℚ] u; simp [u]
  have h1r : TauCeti.Comodule.coact (R := ℚ) (C := Fin 2 →₀ ℚ) u = u ⊗ₜ[ℚ] e1 := by
    change (1, 0) ⊗ₜ[ℚ] e1 + (0 : ℚ × ℚ) ⊗ₜ[ℚ] e0 = u ⊗ₜ[ℚ] e1; simp [u]
  have h2l : LeftComodule.lcoact (R := ℚ) (C := Fin 2 →₀ ℚ) v = e1 ⊗ₜ[ℚ] v := by
    change e0 ⊗ₜ[ℚ] (0 : ℚ × ℚ) + e1 ⊗ₜ[ℚ] (0, 1) = e1 ⊗ₜ[ℚ] v; simp [v]
  have h2r : TauCeti.Comodule.coact (R := ℚ) (C := Fin 2 →₀ ℚ) v = v ⊗ₜ[ℚ] e0 := by
    change (0 : ℚ × ℚ) ⊗ₜ[ℚ] e1 + (0, 1) ⊗ₜ[ℚ] e0 = v ⊗ₜ[ℚ] e0; simp [v]
  have hq1l : LeftComodule.lcoact (R := ℚ) (C := Fin 2 →₀ ℚ) q1 = e1 ⊗ₜ[ℚ] q1 := by
    rw [← cotensorPowerOneEquiv_symm_lcoact, h2l, LinearMap.lTensor_tmul]; rfl
  have hq1r : TauCeti.Comodule.coact (R := ℚ) (C := Fin 2 →₀ ℚ) q1 = q1 ⊗ₜ[ℚ] e0 := by
    rw [← cotensorPowerOneEquiv_symm_coact, h2r, LinearMap.rTensor_tmul]; rfl
  have hpq_mem : (cotensorPowerOneEquiv ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) c1) ⊗ₜ[ℚ] q1 ∈
      cotensorProduct ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) (cotensorPower ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) 1) := by
    rw [mem_cotensorProduct_iff]; simp [c1, h1r, hq1l]
  let c2 : cotensorPower ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) 2 :=
    (cotensorPowerSuccEquiv ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) 1).symm
      ⟨(cotensorPowerOneEquiv ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) c1) ⊗ₜ[ℚ] q1, hpq_mem⟩
  let x1 := cotensorIncl ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) 1 c1
  let x2 := cotensorIncl ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) 2 c2
  have hc1_ne : c1 ≠ 0 := fun h ↦ by
    have h' := congrArg (cotensorPowerOneEquiv ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ)) h
    simp only [c1, u, LinearEquiv.apply_symm_apply, map_zero] at h'
    exact one_ne_zero (congrArg Prod.fst h')
  have huq1_ne : (cotensorPowerOneEquiv ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) c1) ⊗ₜ[ℚ] q1 ≠ 0 := fun h ↦ by
    have h1 := congrArg ((_root_.TensorProduct.lid ℚ ℚ).toLinearMap ∘ₗ
      _root_.TensorProduct.map (LinearMap.fst ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ) ∘ₗ
      (cotensorPowerOneEquiv ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ)).toLinearMap.lTensor (ℚ × ℚ)) h
    simp [c1, q1, u, v] at h1
  have hc2_ne : c2 ≠ 0 := fun h ↦ huq1_ne <| by
    simpa [c2] using
      congrArg (fun z ↦ ((cotensorPowerSuccEquiv ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) 1) z).val) h
  refine ⟨x1, x2, fun h ↦ hc1_ne (cotensorIncl_injective 1 (h.trans (map_zero _).symm)),
    fun h ↦ hc2_ne (cotensorIncl_injective 2 (h.trans (map_zero _).symm)),
    cotensorIncl_mem_cotensorGrade 1 c1, cotensorIncl_mem_cotensorGrade 2 c2,
    by simp [x1, c1, u], ?_⟩
  have hsplit11 : cotensorSplit ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) 1 1 c2 = c1 ⊗ₜ[ℚ] q1 := by
    apply rTensor_inj (cotensorPowerOneEquiv ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ)).toLinearMap
      (cotensorPowerOneEquiv ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ)).injective
    rw [cotensorSplit_one_succ]; simp [c2, c1, u]
  have hc2coe : (cotensorPowerSuccEquiv ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) 1 c2).val = u ⊗ₜ[ℚ] q1 := by
    simp [c2, c1, u]
  have hc2_lcoact : LeftComodule.lcoact (R := ℚ) (C := Fin 2 →₀ ℚ) c2 = e0 ⊗ₜ[ℚ] c2 := by
    apply lTensor_inj (cotensorPowerSuccEquiv ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) 1).toLinearMap
      (cotensorPowerSuccEquiv ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) 1).injective
    rw [cotensorPowerSuccEquiv_lcoact, LinearMap.lTensor_tmul]
    apply lTensor_inj (cotensorProduct ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ)
      (cotensorPower ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) 1)).subtype Subtype.val_injective
    rw [coe_lcoact_cotensorProduct, LinearMap.lTensor_tmul]
    change _ = e0 ⊗ₜ[ℚ] (cotensorPowerSuccEquiv ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) 1 c2).val
    rw [hc2coe, LinearMap.rTensor_tmul, h1l, _root_.TensorProduct.assoc_tmul]
  have hc2_coact : TauCeti.Comodule.coact (R := ℚ) (C := Fin 2 →₀ ℚ) c2 = c2 ⊗ₜ[ℚ] e0 := by
    apply rTensor_inj (cotensorPowerSuccEquiv ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) 1).toLinearMap
      (cotensorPowerSuccEquiv ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) 1).injective
    rw [cotensorPowerSuccEquiv_coact, LinearMap.rTensor_tmul]
    apply rTensor_inj (cotensorProduct ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ)
      (cotensorPower ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) 1)).subtype Subtype.val_injective
    rw [coe_coact_cotensorProduct, LinearMap.rTensor_tmul]
    change _ = (cotensorPowerSuccEquiv ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) 1 c2).val ⊗ₜ[ℚ] e0
    rw [hc2coe, LinearMap.lTensor_tmul, hq1r, _root_.TensorProduct.assoc_symm_tmul]
  have hsplit02 : cotensorSplit ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) 0 2 c2 =
      (cotensorPowerZeroEquiv ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ)).symm e0 ⊗ₜ[ℚ] c2 := by
    rw [cotensorSplit_zero, cotensorPowerCongr_self, hc2_lcoact, LinearMap.rTensor_tmul]; rfl
  change Coalgebra.comul (R := ℚ) (cotensorIncl ℚ (Fin 2 →₀ ℚ) (ℚ × ℚ) 2 c2) = _
  rw [cotensorComul_cotensorIncl, show Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [cotensorInclZero_apply, hsplit02, hc2_coact, hsplit11, x1, x2, q1, v, add_assoc]

end Witnesses

end Coalgebra
