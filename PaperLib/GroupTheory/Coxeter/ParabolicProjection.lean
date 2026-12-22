module

public import PaperLib.GroupTheory.Coxeter.TitsCone

import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Group

/-!
# Parabolic Subgroups, Chamber Projections, and Fixed-Chamber Symmetry

For a finite Coxeter system `cs: CoxeterSystem M W` acting on `Module.Dual ℝ (B →₀ ℝ)` via
`cs.dualRepresentation`, this module develops the parabolic closure, parabolic root subsystems,
relative chambers, and Tits chamber projection operators, and establishes the parabolic
fixed-chamber symmetry identity underlying the Blessenohl--Hohlweg--Schocker symmetry theorem.

## Main declarations

* `PaperLib.Coxeter.IsParabolic`: conjugates of standard parabolic subgroups.
* `PaperLib.Coxeter.parabolicClosure`: the smallest parabolic subgroup containing a set `A: Set W`.
* `PaperLib.Coxeter.parabolicCore`: the largest `q`-normalized parabolic subgroup inside `P`.
* `PaperLib.Coxeter.parabolicRoots`: the geometric root subsystem `Φ_R` of a subgroup `R ≤ W`.
* `PaperLib.Coxeter.parabolicChambers`: the relative chamber set `Ch(R)` of `R`-sign patterns,
  equipped with the simply transitive action of `R` (`parabolicChambers_simply_transitive`).
* `PaperLib.Coxeter.chamberProj`: the Tits chamber projection `proj_R(φ, C)` on `Ch(R)`, together
  with its normalizer equivariance, idempotence, perturbation composition, and absorption lemmas.

* D. Blessenohl, C. Hohlweg, M. Schocker (2005), *A symmetry of the descent algebra of a finite
  Coxeter group*, Adv. Math. 193(2), 416--437.
* N. Bourbaki (1968), *Groupes et algèbres de Lie*, Chapitres IV--VI, Hermann, Paris.
*
:
  * `PaperLib.Coxeter.IsParabolic`,
    `PaperLib.Coxeter.parabolicClosure`, `PaperLib.Coxeter.parabolicCore`.
  * `PaperLib.Coxeter.isParabolic_parabolicClosure`,
    `PaperLib.Coxeter.parabolicClosure_le_iff`, `PaperLib.Coxeter.isParabolic_parabolicCore`,
    `PaperLib.Coxeter.parabolicCore_inf`.
  * `PaperLib.Coxeter.parabolicRoots`,
    `PaperLib.Coxeter.signPattern`, `PaperLib.Coxeter.parabolicChambers`,
    `PaperLib.Coxeter.chamberProj`.
  * `PaperLib.Coxeter.parabolicChambers_simply_transitive`,
    `PaperLib.Coxeter.chamberProj_mem_parabolicChambers`,
    `PaperLib.Coxeter.chamberProj_normalizer_equiv`, `PaperLib.Coxeter.chamberProj_idem`,
    `PaperLib.Coxeter.chamberProj_absorb`.
-/

public section

namespace PaperLib.Coxeter

section ParabolicSubgroups

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private lemma dualRep_mul (u v : W) (φ : Module.Dual ℝ (B →₀ ℝ)) :
    cs.dualRepresentation (u * v) φ =
      cs.dualRepresentation u (cs.dualRepresentation v φ) := by
  rw [map_mul, mul_apply_eq_comp]

/-- A subgroup `P ≤ W` is **parabolic** if it is conjugate in `W` to a standard parabolic subgroup
`cs.parabolic J`. -/
def IsParabolic (P : Subgroup W) : Prop :=
  ∃ u : W, ∃ J : Set B, P = Subgroup.map (MulAut.conj u).toMonoidHom (cs.parabolic J)

theorem isParabolic_iff {P : Subgroup W} :
    IsParabolic cs P ↔
      ∃ u : W, ∃ J : Set B, P = Subgroup.map (MulAut.conj u).toMonoidHom (cs.parabolic J) :=
  Iff.rfl

/-- The **parabolic closure** of a subset `A : Set W` is the subgroup of elements fixing every
linear functional in `Module.Dual ℝ (B →₀ ℝ)` fixed by all elements of `A`. -/
noncomputable def parabolicClosure (A : Set W) : Subgroup W where
  carrier :=
    {w : W | ∀ φ : Module.Dual ℝ (B →₀ ℝ),
      (∀ a ∈ A, cs.dualRepresentation a φ = φ) → cs.dualRepresentation w φ = φ}
  mul_mem' {u v} hu hv φ hφ := by
    rw [dualRep_mul, hv φ hφ, hu φ hφ]
  one_mem' φ _ := by simp
  inv_mem' {u} hu φ hφ := by
    have h := congrArg (cs.dualRepresentation u⁻¹) (hu φ hφ)
    simpa using h.symm

/-- The **parabolic core** `H(P, q) = ⋂_{k : ℤ} q^k P q^{-k}`: the largest subgroup of `P`
normalized by `q`. -/
noncomputable def parabolicCore (P : Subgroup W) (q : W) : Subgroup W :=
  ⨅ k : ℤ, Subgroup.map (MulAut.conj (q ^ k)).toMonoidHom P

@[simp]
theorem isParabolic_parabolic (J : Set B) : IsParabolic cs (cs.parabolic J) :=
  ⟨1, J, by ext w; simp⟩

@[simp]
theorem isParabolic_bot : IsParabolic cs ⊥ := by
  rw [← cs.parabolic_empty]
  exact isParabolic_parabolic cs ∅

@[simp]
theorem isParabolic_top : IsParabolic cs ⊤ := by
  rw [← cs.parabolic_univ]
  exact isParabolic_parabolic cs Set.univ

theorem isParabolic_map_conj {P : Subgroup W} (hP : IsParabolic cs P) (g : W) :
    IsParabolic cs (Subgroup.map (MulAut.conj g).toMonoidHom P) := by
  rcases hP with ⟨u, J, rfl⟩
  refine ⟨g * u, J, ?_⟩
  ext w
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, by group⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨u * x * u⁻¹, ⟨x, hx, rfl⟩, by group⟩

/-- In a finite Coxeter system, a subgroup `P ≤ W` is parabolic if and only if it is the
contragredient stabilizer `cs.dualStabilizer φ` of some linear functional `φ`. -/
theorem isParabolic_iff_exists_dualStabilizer [Finite W] {P : Subgroup W} :
    IsParabolic cs P ↔ ∃ φ : Module.Dual ℝ (B →₀ ℝ), P = cs.dualStabilizer φ := by
  constructor
  · rintro ⟨u, J, rfl⟩
    obtain ⟨φ₀, hφ₀⟩ := cs.fundamentalFace_nonempty J
    obtain ⟨hφ₀c, hφ₀w⟩ := cs.mem_fundamentalFace.mp hφ₀
    refine ⟨cs.dualRepresentation u φ₀, ?_⟩
    rw [cs.dualStabilizer_dualRepresentation_eq_map_parabolic hφ₀c u, hφ₀w]
  · rintro ⟨φ, rfl⟩
    have hmem : φ ∈ cs.titsCone := by
      rw [cs.titsCone_eq_univ_iff_finite.mpr inferInstance]
      trivial
    obtain ⟨u, hφu⟩ := cs.mem_titsCone.mp hmem
    rw [cs.chamber_def] at hφu
    obtain ⟨ψ, hψ, rfl⟩ := hφu
    exact ⟨u, cs.wallStabilizerSet ψ, cs.dualStabilizer_dualRepresentation_eq_map_parabolic hψ u⟩

/-- Avoidance of finitely many proper `ℝ`-subspaces of a real vector space. -/
theorem exists_notMem_finset_submodules {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Finset (Submodule ℝ E)) (hs : ∀ S ∈ s, S ≠ ⊤) :
    ∃ v : E, ∀ S ∈ s, v ∉ S := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert S t hSt ih =>
    obtain ⟨v, hv⟩ := ih fun T hT ↦ hs T (Finset.mem_insert_of_mem hT)
    have hSne : S ≠ ⊤ := hs S (Finset.mem_insert_self S t)
    obtain ⟨w, hw⟩ : ∃ w : E, w ∉ S := by
      by_contra h
      push Not at h
      exact hSne (top_unique fun x _ ↦ h x)
    have hbad : ∀ T ∈ insert S t, Set.Subsingleton {r : ℝ | v + r • w ∈ T} := by
      intro T hT r₁ hr₁ r₂ hr₂
      by_contra hne
      have hsub : (r₁ - r₂) • w ∈ T := by
        have h := T.sub_mem hr₁ hr₂
        have heq : (v + r₁ • w) - (v + r₂ • w) = (r₁ - r₂) • w := by
          rw [sub_smul]; abel
        rwa [heq] at h
      have hwT : w ∈ T := by
        have h := T.smul_mem (r₁ - r₂)⁻¹ hsub
        rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at h
      rcases Finset.mem_insert.mp hT with rfl | hTt
      · exact hw hwT
      · have hvT : v ∈ T := by
          have h := T.sub_mem hr₁ (T.smul_mem r₁ hwT)
          simpa using h
        exact hv T hTt hvT
    have hfin : (⋃ T ∈ insert S t, {r : ℝ | v + r • w ∈ T}).Finite :=
      (insert S t).finite_toSet.biUnion fun T hT ↦ (hbad T hT).finite
    obtain ⟨r, hr⟩ := (Set.infinite_univ.sdiff hfin).nonempty
    refine ⟨v + r • w, fun T hT hmem ↦ hr.2 ?_⟩
    exact Set.mem_biUnion hT hmem

/-- Every subset `A : Set W` of a finite Coxeter group has a generic fixed functional `φ` whose
stabilizer is precisely `parabolicClosure cs A`. -/
theorem exists_dualStabilizer_eq_parabolicClosure [Finite W] (A : Set W) :
    ∃ φ : Module.Dual ℝ (B →₀ ℝ),
      (∀ a ∈ A, cs.dualRepresentation a φ = φ) ∧
        cs.dualStabilizer φ = parabolicClosure cs A := by
  classical
  let _ := Fintype.ofFinite W
  let E : Submodule ℝ (Module.Dual ℝ (B →₀ ℝ)) :=
    { carrier := {φ | ∀ a ∈ A, cs.dualRepresentation a φ = φ}
      add_mem' := fun {φ₁ φ₂} h₁ h₂ a ha ↦ by rw [map_add, h₁ a ha, h₂ a ha]
      zero_mem' := fun a _ ↦ by simp
      smul_mem' := fun c {φ} h a ha ↦ by rw [map_smul, h a ha] }
  let fixSub (w : W) : Submodule ℝ E :=
    { carrier := {φ : E | cs.dualRepresentation w φ.val = φ.val}
      add_mem' := fun {φ₁ φ₂} h₁ h₂ ↦ by
        change cs.dualRepresentation w (φ₁.val + φ₂.val) = φ₁.val + φ₂.val
        rw [map_add, h₁, h₂]
      zero_mem' := by change cs.dualRepresentation w 0 = 0; simp
      smul_mem' := fun c {φ} h ↦ by
        change cs.dualRepresentation w (c • φ.val) = c • φ.val
        rw [map_smul, h] }
  let bad : Finset W := Finset.univ.filter fun w ↦ w ∉ parabolicClosure cs A
  have hproper : ∀ w ∈ bad, fixSub w ≠ ⊤ := by
    intro w hw htop
    have hnot : w ∉ parabolicClosure cs A := (Finset.mem_filter.mp hw).2
    apply hnot
    intro φ hφ
    have hmem : (⟨φ, hφ⟩ : E) ∈ fixSub w := htop ▸ Submodule.mem_top
    exact hmem
  obtain ⟨φ, hφ⟩ := exists_notMem_finset_submodules (bad.image fixSub) (by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨w, hw, rfl⟩
    exact hproper w hw)
  refine ⟨φ.val, φ.property, ?_⟩
  ext w
  simp only [CoxeterSystem.mem_dualStabilizer_iff]
  constructor
  · intro hw
    by_contra hnot
    have hwbad : w ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hnot⟩
    exact hφ (fixSub w) (Finset.mem_image_of_mem fixSub hwbad) hw
  · intro hw
    exact hw φ.val φ.property

theorem isParabolic_parabolicClosure [Finite W] (A : Set W) :
    IsParabolic cs (parabolicClosure cs A) := by
  obtain ⟨φ, -, hφ⟩ := exists_dualStabilizer_eq_parabolicClosure cs A
  exact (isParabolic_iff_exists_dualStabilizer cs).mpr ⟨φ, hφ.symm⟩

theorem subset_parabolicClosure (A : Set W) : A ⊆ (parabolicClosure cs A : Set W) :=
  fun a ha _ hφ ↦ hφ a ha

theorem parabolicClosure_le_iff [Finite W] {A : Set W} {P : Subgroup W} (hP : IsParabolic cs P) :
    parabolicClosure cs A ≤ P ↔ A ⊆ (P : Set W) := by
  constructor
  · exact fun hle ↦ (subset_parabolicClosure cs A).trans hle
  · intro hAP
    obtain ⟨φ, rfl⟩ := (isParabolic_iff_exists_dualStabilizer cs).mp hP
    intro w hw
    rw [cs.mem_dualStabilizer_iff]
    exact hw φ fun a ha ↦ cs.mem_dualStabilizer_iff.mp (hAP ha)

theorem parabolicClosure_eq_self [Finite W] {P : Subgroup W} (hP : IsParabolic cs P) :
    parabolicClosure cs (P : Set W) = P :=
  le_antisymm ((parabolicClosure_le_iff cs hP).mpr Set.Subset.rfl) (subset_parabolicClosure cs _)

theorem parabolicClosure_mono {A B : Set W} (hAB : A ⊆ B) :
    parabolicClosure cs A ≤ parabolicClosure cs B :=
  fun _ hw φ hφ ↦ hw φ fun a ha ↦ hφ a (hAB ha)

theorem parabolicClosure_map_conj (g : W) (A : Set W) :
    parabolicClosure cs ((fun a ↦ g * a * g⁻¹) '' A) =
      Subgroup.map (MulAut.conj g).toMonoidHom (parabolicClosure cs A) := by
  ext w
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · intro hw
    refine ⟨g⁻¹ * w * g, fun φ hφ ↦ ?_, by group⟩
    have hψ : ∀ b ∈ (fun a ↦ g * a * g⁻¹) '' A,
        cs.dualRepresentation b (cs.dualRepresentation g φ) = cs.dualRepresentation g φ := by
      rintro _ ⟨a, ha, rfl⟩
      calc cs.dualRepresentation (g * a * g⁻¹) (cs.dualRepresentation g φ)
          = cs.dualRepresentation ((g * a * g⁻¹) * g) φ := (dualRep_mul cs _ _ _).symm
        _ = cs.dualRepresentation (g * a) φ := by congr 2; group
        _ = cs.dualRepresentation g (cs.dualRepresentation a φ) := dualRep_mul cs _ _ _
        _ = cs.dualRepresentation g φ := by rw [hφ a ha]
    have hwg := hw (cs.dualRepresentation g φ) hψ
    calc cs.dualRepresentation (g⁻¹ * w * g) φ
        = cs.dualRepresentation g⁻¹ (cs.dualRepresentation w (cs.dualRepresentation g φ)) := by
            rw [mul_assoc, dualRep_mul, dualRep_mul]
      _ = cs.dualRepresentation g⁻¹ (cs.dualRepresentation g φ) := by rw [hwg]
      _ = φ := Representation.inv_self_apply cs.dualRepresentation g φ
  · rintro ⟨x, hx, rfl⟩ φ hφ
    have hψ : ∀ a ∈ A,
        cs.dualRepresentation a (cs.dualRepresentation g⁻¹ φ) = cs.dualRepresentation g⁻¹ φ := by
      intro a ha
      have hga := hφ (g * a * g⁻¹) ⟨a, ha, rfl⟩
      calc cs.dualRepresentation a (cs.dualRepresentation g⁻¹ φ)
          = cs.dualRepresentation (a * g⁻¹) φ := (dualRep_mul cs _ _ _).symm
        _ = cs.dualRepresentation (g⁻¹ * (g * a * g⁻¹)) φ := by congr 2; group
        _ = cs.dualRepresentation g⁻¹ (cs.dualRepresentation (g * a * g⁻¹) φ) :=
            dualRep_mul cs _ _ _
        _ = cs.dualRepresentation g⁻¹ φ := by rw [hga]
    have hxg := hx (cs.dualRepresentation g⁻¹ φ) hψ
    calc cs.dualRepresentation (g * x * g⁻¹) φ
        = cs.dualRepresentation g (cs.dualRepresentation x (cs.dualRepresentation g⁻¹ φ)) := by
            rw [mul_assoc, dualRep_mul, dualRep_mul]
      _ = cs.dualRepresentation g (cs.dualRepresentation g⁻¹ φ) := by rw [hxg]
      _ = φ := Representation.self_inv_apply cs.dualRepresentation g φ

theorem isParabolic_iInf [Finite W] {ι : Type*} (f : ι → Subgroup W)
    (hf : ∀ i, IsParabolic cs (f i)) : IsParabolic cs (⨅ i, f i) := by
  have heq : ⨅ i, f i = parabolicClosure cs ((⨅ i, f i : Subgroup W) : Set W) := by
    refine le_antisymm (subset_parabolicClosure cs _) ?_
    refine le_iInf fun i ↦ (parabolicClosure_le_iff cs (hf i)).mpr ?_
    exact iInf_le f i
  rw [heq]
  exact isParabolic_parabolicClosure cs _

theorem isParabolic_inf [Finite W] {P Q : Subgroup W} (hP : IsParabolic cs P)
    (hQ : IsParabolic cs Q) : IsParabolic cs (P ⊓ Q) := by
  have heq : P ⊓ Q = ⨅ b : Bool, if b then P else Q := by
    ext w; simp [Bool.forall_bool, and_comm]
  rw [heq]
  exact isParabolic_iInf cs _ fun b ↦ by cases b <;> assumption

theorem isParabolic_parabolicCore [Finite W] {P : Subgroup W} (hP : IsParabolic cs P) (q : W) :
    IsParabolic cs (parabolicCore P q) :=
  isParabolic_iInf cs _ fun k ↦ isParabolic_map_conj cs hP (q ^ k)

theorem parabolicCore_le (P : Subgroup W) (q : W) : parabolicCore P q ≤ P := by
  intro w hw
  have h0 := Subgroup.mem_iInf.mp hw 0
  simp only [zpow_zero, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, one_mul,
    inv_one, mul_one, exists_eq_right] at h0
  exact h0

theorem mem_parabolicCore_iff {P : Subgroup W} {q w : W} :
    w ∈ parabolicCore P q ↔ ∀ k : ℤ, q ^ (-k) * w * q ^ k ∈ P := by
  simp only [parabolicCore, Subgroup.mem_iInf, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply]
  constructor
  · intro h k
    obtain ⟨x, hx, hxq⟩ := h k
    have : q ^ (-k) * w * q ^ k = x := by
      rw [← hxq, zpow_neg]
      group
    rwa [this]
  · intro h k
    refine ⟨q ^ (-k) * w * q ^ k, h k, ?_⟩
    rw [zpow_neg]
    group

theorem parabolicCore_conj_mem {P : Subgroup W} {q w : W} (hw : w ∈ parabolicCore P q) :
    q * w * q⁻¹ ∈ parabolicCore P q := by
  rw [mem_parabolicCore_iff] at hw ⊢
  intro k
  have h := hw (k - 1)
  have heq : q ^ (-k) * (q * w * q⁻¹) * q ^ k = q ^ (-(k - 1)) * w * q ^ (k - 1) := by
    rw [show -(k - 1) = -k + 1 by ring, zpow_add, zpow_one, zpow_sub, zpow_one]
    group
  rwa [heq]

theorem parabolicCore_inv_conj_mem {P : Subgroup W} {q w : W} (hw : w ∈ parabolicCore P q) :
    q⁻¹ * w * q ∈ parabolicCore P q := by
  rw [mem_parabolicCore_iff] at hw ⊢
  intro k
  have h := hw (k + 1)
  have heq : q ^ (-k) * (q⁻¹ * w * q) * q ^ k = q ^ (-(k + 1)) * w * q ^ (k + 1) := by
    rw [show -(k + 1) = -k - 1 by ring, zpow_sub, zpow_one, zpow_add, zpow_one]
    group
  rwa [heq]

theorem mem_normalizer_parabolicCore (P : Subgroup W) (q : W) :
    q ∈ Subgroup.normalizer (parabolicCore P q : Set W) := by
  rw [Subgroup.mem_normalizer_iff]
  intro w
  constructor
  · exact parabolicCore_conj_mem
  · intro h
    have h' := parabolicCore_inv_conj_mem h
    have heq : q⁻¹ * (q * w * q⁻¹) * q = w := by group
    rwa [heq] at h'

theorem le_parabolicCore_of_le_of_mem_normalizer {R P : Subgroup W} {q : W} (hRP : R ≤ P)
    (hq : q ∈ Subgroup.normalizer (R : Set W)) : R ≤ parabolicCore P q := by
  intro w hw
  rw [mem_parabolicCore_iff]
  intro k
  have hqk : q ^ (-k) ∈ Subgroup.normalizer (R : Set W) := zpow_mem hq (-k)
  have hmem : q ^ (-k) * w * q ^ k ∈ R := by
    have := (Subgroup.mem_normalizer_iff.mp hqk w).mp hw
    simpa [zpow_neg] using this
  exact hRP hmem

theorem parabolicCore_eq_self_of_mem_normalizer {P : Subgroup W} {q : W}
    (hq : q ∈ Subgroup.normalizer (P : Set W)) : parabolicCore P q = P :=
  le_antisymm (parabolicCore_le P q) (le_parabolicCore_of_le_of_mem_normalizer le_rfl hq)

theorem parabolicCore_inf (P Q : Subgroup W) (q : W) :
    parabolicCore (P ⊓ Q) q = parabolicCore P q ⊓ parabolicCore Q q := by
  ext w
  simp only [mem_parabolicCore_iff, Subgroup.mem_inf, forall_and]

theorem parabolicCore_map_conj (g : W) (P : Subgroup W) (q : W) :
    parabolicCore (Subgroup.map (MulAut.conj g).toMonoidHom P) (g * q * g⁻¹) =
      Subgroup.map (MulAut.conj g).toMonoidHom (parabolicCore P q) := by
  ext w
  simp only [mem_parabolicCore_iff, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  have hpow : ∀ n : ℤ, (g * q * g⁻¹) ^ n = g * q ^ n * g⁻¹ := fun n ↦ by
    change ((MulAut.conj g) q) ^ n = (MulAut.conj g) (q ^ n)
    exact (map_zpow (MulAut.conj g) q n).symm
  constructor
  · intro hw
    refine ⟨g⁻¹ * w * g, fun k ↦ ?_, by group⟩
    obtain ⟨x, hx, hxeq⟩ := hw k
    have heq : q ^ (-k) * (g⁻¹ * w * g) * q ^ k = x := by
      have h1 : g * x * g⁻¹ = g * (q ^ (-k) * (g⁻¹ * w * g) * q ^ k) * g⁻¹ := by
        rw [hxeq, hpow (-k), hpow k]; group
      have h2 := congrArg (fun t ↦ g⁻¹ * t * g) h1
      simpa [mul_assoc] using h2.symm
    rwa [heq]
  · rintro ⟨x, hx, rfl⟩ k
    refine ⟨q ^ (-k) * x * q ^ k, hx k, ?_⟩
    rw [hpow (-k), hpow k]
    group

end ParabolicSubgroups

/-! ### Parabolic root subsystems, relative chambers, and chamber projection -/

section ChamberProjection

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Three-valued real sign function taking values in `{-1, 0, 1} ⊆ ℤ`. -/
noncomputable def rootSign (x : ℝ) : ℤ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

theorem rootSign_pos {x : ℝ} (hx : 0 < x) : rootSign x = 1 := by simp [rootSign, hx]

theorem rootSign_neg {x : ℝ} (hx : x < 0) : rootSign x = -1 := by
  simp [rootSign, not_lt.mpr hx.le, hx]

theorem rootSign_zero : rootSign 0 = 0 := by simp [rootSign]

theorem rootSign_neg_val (x : ℝ) : rootSign (-x) = -rootSign x := by
  unfold rootSign
  split_ifs <;> linarith

theorem rootSign_eq_zero_iff {x : ℝ} : rootSign x = 0 ↔ x = 0 := by
  unfold rootSign
  split_ifs with h1 h2
  · simp [h1.ne']
  · simp [h2.ne]
  · simp [le_antisymm (not_lt.mp h1) (not_lt.mp h2)]

theorem rootSign_mul_pos {c x : ℝ} (hc : 0 < c) : rootSign (c * x) = rootSign x := by
  unfold rootSign
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hcx : c * x < 0 := mul_neg_of_pos_of_neg hc hx
    simp [not_lt.mpr hx.le, hx, not_lt.mpr hcx.le, hcx]
  · simp
  · have hcx : 0 < c * x := mul_pos hc hx
    simp [hx, hcx]

/-- The canonical functional `v₀ ∈ cs.openFundamentalChamber` sending every simple root to `1`. -/
noncomputable def baseDualFunctional : Module.Dual ℝ (B →₀ ℝ) :=
  Finsupp.linearCombination ℝ (fun _ : B ↦ (1 : ℝ))

theorem baseDualFunctional_mem_openFundamentalChamber :
    baseDualFunctional (B := B) ∈ cs.openFundamentalChamber := by
  rw [cs.mem_openFundamentalChamber]
  intro i
  simp [baseDualFunctional]

theorem baseDualFunctional_apply_pos {v : B →₀ ℝ} (hv : 0 < v) : 0 < baseDualFunctional v := by
  have hsum : v.sum (fun i a ↦ a • Finsupp.single i (1 : ℝ)) = v := by simp
  have hne : v ≠ 0 := hv.ne'
  obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hvi₀ : 0 < v i₀ := lt_of_le_of_ne (hv.le i₀) (Finsupp.mem_support_iff.mp hi₀).symm
  rw [← hsum, map_finsuppSum, Finsupp.sum]
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, hi₀, ?_⟩
  · change 0 ≤ baseDualFunctional (v i • Finsupp.single i (1 : ℝ))
    simp only [baseDualFunctional, map_smul, Finsupp.linearCombination_single, smul_eq_mul, mul_one]
    exact hv.le i
  · change 0 < baseDualFunctional (v i₀ • Finsupp.single i₀ (1 : ℝ))
    simpa [baseDualFunctional] using hvi₀

/-- The root subsystem `Φ_R` of a subgroup `R ≤ W`: geometric roots annihilated by every
functional fixed by `R`. -/
def parabolicRoots (R : Subgroup W) : Set (B →₀ ℝ) :=
  {β ∈ cs.geometricRoots | ∀ φ : Module.Dual ℝ (B →₀ ℝ), R ≤ cs.dualStabilizer φ → φ β = 0}

theorem mem_parabolicRoots_iff {R : Subgroup W} {β : B →₀ ℝ} :
    β ∈ parabolicRoots cs R ↔
      β ∈ cs.geometricRoots ∧ ∀ φ : Module.Dual ℝ (B →₀ ℝ), R ≤ cs.dualStabilizer φ → φ β = 0 :=
  Iff.rfl

private lemma refl_mem_dualStabilizer_iff (φ : Module.Dual ℝ (B →₀ ℝ)) (w : W) (i : B) :
    w * cs.simple i * w⁻¹ ∈ cs.dualStabilizer φ ↔
      φ (cs.geometricRepresentation w (Finsupp.single i 1)) = 0 := by
  rw [cs.mem_dualStabilizer_iff]
  have hiff :
      cs.dualRepresentation (w * cs.simple i * w⁻¹) φ = φ ↔
        cs.dualRepresentation (cs.simple i) (cs.dualRepresentation w⁻¹ φ) =
          cs.dualRepresentation w⁻¹ φ := by
    constructor
    · intro h
      calc cs.dualRepresentation (cs.simple i) (cs.dualRepresentation w⁻¹ φ)
          = cs.dualRepresentation (cs.simple i * w⁻¹) φ := (dualRep_mul cs _ _ _).symm
        _ = cs.dualRepresentation (w⁻¹ * (w * cs.simple i * w⁻¹)) φ := by congr 2; group
        _ = cs.dualRepresentation w⁻¹ (cs.dualRepresentation (w * cs.simple i * w⁻¹) φ) :=
            dualRep_mul cs _ _ _
        _ = cs.dualRepresentation w⁻¹ φ := by rw [h]
    · intro h
      calc cs.dualRepresentation (w * cs.simple i * w⁻¹) φ
          = cs.dualRepresentation w
              (cs.dualRepresentation (cs.simple i) (cs.dualRepresentation w⁻¹ φ)) := by
              rw [mul_assoc, dualRep_mul, dualRep_mul]
        _ = cs.dualRepresentation w (cs.dualRepresentation w⁻¹ φ) := by rw [h]
        _ = φ := Representation.self_inv_apply cs.dualRepresentation w φ
  rw [hiff, cs.dualRepresentation_simple_eq_self_iff, cs.mem_wallStabilizerSet,
    cs.dualRepresentation_apply, inv_inv]

theorem parabolicRoots_dualStabilizer (ψ : Module.Dual ℝ (B →₀ ℝ)) :
    parabolicRoots cs (cs.dualStabilizer ψ) = {β ∈ cs.geometricRoots | ψ β = 0} := by
  ext β
  simp only [parabolicRoots, Set.mem_sep_iff]
  refine and_congr_right fun hβ ↦ ⟨fun h ↦ h ψ le_rfl, fun hψ φ hle ↦ ?_⟩
  obtain ⟨w, i, rfl⟩ := cs.mem_geometricRoots.mp hβ
  have href : w * cs.simple i * w⁻¹ ∈ cs.dualStabilizer ψ :=
    (refl_mem_dualStabilizer_iff cs ψ w i).mpr hψ
  exact (refl_mem_dualStabilizer_iff cs φ w i).mp (hle href)

theorem mem_parabolicRoots_parabolic_iff (J : Set B) {β : B →₀ ℝ} :
    β ∈ parabolicRoots cs (cs.parabolic J) ↔
      β ∈ cs.geometricRoots ∧ β ∈ CoxeterSystem.rootSubspace J := by
  obtain ⟨φ, hφ⟩ := cs.fundamentalFace_nonempty J
  obtain ⟨hφc, hφw⟩ := cs.mem_fundamentalFace.mp hφ
  have hstab : cs.dualStabilizer φ = cs.parabolic J := by
    rw [cs.dualStabilizer_eq_parabolic hφc, hφw]
  rw [← hstab, parabolicRoots_dualStabilizer]
  simp only [Set.mem_sep_iff]
  refine and_congr_right fun hβ ↦ ?_
  have hpos_iff : ∀ v : B →₀ ℝ, 0 < v → (φ v = 0 ↔ v ∈ CoxeterSystem.rootSubspace J) := by
    intro v hv
    rw [CoxeterSystem.mem_rootSubspace_iff]
    have hsum : v.sum (fun i a ↦ a • Finsupp.single i (1 : ℝ)) = v := by simp
    have heq : φ v = ∑ i ∈ v.support, v i * φ (Finsupp.single i 1) := by
      conv_lhs => rw [← hsum]
      rw [map_finsuppSum, Finsupp.sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul]
    rw [heq]
    have hnn : ∀ i ∈ v.support, 0 ≤ v i * φ (Finsupp.single i 1) := fun i _ ↦
      mul_nonneg (hv.le i) (cs.mem_fundamentalChamber.mp hφc i)
    rw [Finset.sum_eq_zero_iff_of_nonneg hnn]
    constructor
    · intro h i hi
      have hvi : v i ≠ 0 := Finsupp.mem_support_iff.mp hi
      have h0 : φ (Finsupp.single i 1) = 0 := (mul_eq_zero.mp (h i hi)).resolve_left hvi
      have hiwall : i ∈ cs.wallStabilizerSet φ := cs.mem_wallStabilizerSet.mpr h0
      rwa [hφw] at hiwall
    · intro h i hi
      have hiwall : i ∈ cs.wallStabilizerSet φ := hφw.symm ▸ h i hi
      rw [cs.mem_wallStabilizerSet.mp hiwall, mul_zero]
  rcases cs.pos_or_neg_of_mem_geometricRoots hβ with hpos | hneg
  · exact hpos_iff β hpos
  · have h := hpos_iff (-β) (neg_pos.mpr hneg)
    rw [map_neg, neg_eq_zero, Submodule.neg_mem_iff] at h
    exact h

theorem parabolicRoots_top : parabolicRoots cs ⊤ = cs.geometricRoots := by
  rw [← cs.dualStabilizer_zero, parabolicRoots_dualStabilizer]
  ext β; simp

theorem parabolicRoots_bot : parabolicRoots cs ⊥ = ∅ := by
  rw [← cs.parabolic_empty]
  ext β
  simp only [mem_parabolicRoots_parabolic_iff, CoxeterSystem.mem_rootSubspace_iff,
    Set.mem_empty_iff_false, iff_false, not_and]
  intro hβ hsupp
  have hne : β ≠ 0 := by
    rcases cs.pos_or_neg_of_mem_geometricRoots hβ with h | h
    · exact h.ne'
    · exact h.ne
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne
  exact hsupp i hi

theorem parabolicRoots_eq_empty_iff {P : Subgroup W} (hP : IsParabolic cs P) :
    parabolicRoots cs P = ∅ ↔ P = ⊥ := by
  constructor
  · intro hempty
    rcases hP with ⟨u, J, rfl⟩
    have hJ : J = ∅ := by
      ext i
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hi
      have hmem : cs.geometricRepresentation u (Finsupp.single i 1) ∈
          parabolicRoots cs (Subgroup.map (MulAut.conj u).toMonoidHom (cs.parabolic J)) := by
        refine ⟨(cs.geometricRepresentation_apply_mem_geometricRoots_iff u).mpr
          (cs.single_mem_geometricRoots i), fun φ hφ ↦ ?_⟩
        exact (refl_mem_dualStabilizer_iff cs φ u i).mp
          (hφ ⟨cs.simple i, cs.simple_mem_parabolic hi, rfl⟩)
      rw [hempty] at hmem
      exact hmem
    subst hJ
    rw [cs.parabolic_empty]
    ext w; simp
  · rintro rfl
    exact parabolicRoots_bot cs

theorem parabolicRoots_inf [Finite W] {P Q : Subgroup W} (hP : IsParabolic cs P)
    (hQ : IsParabolic cs Q) :
    parabolicRoots cs (P ⊓ Q) = parabolicRoots cs P ∩ parabolicRoots cs Q := by
  obtain ⟨φP, rfl⟩ := (isParabolic_iff_exists_dualStabilizer cs).mp hP
  obtain ⟨φQ, rfl⟩ := (isParabolic_iff_exists_dualStabilizer cs).mp hQ
  obtain ⟨ψ, -, hψstab⟩ :=
    exists_dualStabilizer_eq_parabolicClosure cs
      ((cs.dualStabilizer φP ⊓ cs.dualStabilizer φQ : Subgroup W) : Set W)
  have hPQ : cs.dualStabilizer ψ = cs.dualStabilizer φP ⊓ cs.dualStabilizer φQ := by
    rw [hψstab]
    exact parabolicClosure_eq_self cs
      (isParabolic_inf cs ((isParabolic_iff_exists_dualStabilizer cs).mpr ⟨φP, rfl⟩)
        ((isParabolic_iff_exists_dualStabilizer cs).mpr ⟨φQ, rfl⟩))
  rw [← hPQ, parabolicRoots_dualStabilizer, parabolicRoots_dualStabilizer,
    parabolicRoots_dualStabilizer]
  ext β
  simp only [Set.mem_sep_iff, Set.mem_inter_iff]
  constructor
  · rintro ⟨hβ, hψ0⟩
    obtain ⟨w, i, rfl⟩ := cs.mem_geometricRoots.mp hβ
    have href : w * cs.simple i * w⁻¹ ∈ cs.dualStabilizer φP ⊓ cs.dualStabilizer φQ :=
      hPQ ▸ (refl_mem_dualStabilizer_iff cs ψ w i).mpr hψ0
    refine ⟨⟨cs.mem_geometricRoots.mpr ⟨w, i, rfl⟩,
        (refl_mem_dualStabilizer_iff cs φP w i).mp href.1⟩,
      ⟨cs.mem_geometricRoots.mpr ⟨w, i, rfl⟩,
        (refl_mem_dualStabilizer_iff cs φQ w i).mp href.2⟩⟩
  · rintro ⟨⟨hβ, hP0⟩, ⟨-, hQ0⟩⟩
    obtain ⟨w, i, rfl⟩ := cs.mem_geometricRoots.mp hβ
    have href : w * cs.simple i * w⁻¹ ∈ cs.dualStabilizer ψ := by
      rw [hPQ]
      exact ⟨(refl_mem_dualStabilizer_iff cs φP w i).mpr hP0,
        (refl_mem_dualStabilizer_iff cs φQ w i).mpr hQ0⟩
    exact ⟨cs.mem_geometricRoots.mpr ⟨w, i, rfl⟩,
      (refl_mem_dualStabilizer_iff cs ψ w i).mp href⟩

theorem geometricRepresentation_mem_parabolicRoots_conj (g : W) (R : Subgroup W)
    {β : B →₀ ℝ} :
    cs.geometricRepresentation g β ∈
        parabolicRoots cs (Subgroup.map (MulAut.conj g).toMonoidHom R) ↔
      β ∈ parabolicRoots cs R := by
  simp only [parabolicRoots, Set.mem_sep_iff,
    cs.geometricRepresentation_apply_mem_geometricRoots_iff]
  refine and_congr_right fun _ ↦ ⟨fun h φ hφ ↦ ?_, fun h φ hφ ↦ ?_⟩
  · have hle : Subgroup.map (MulAut.conj g).toMonoidHom R ≤
        cs.dualStabilizer (cs.dualRepresentation g φ) := by
      rw [cs.dualStabilizer_dualRepresentation]
      exact Subgroup.map_mono hφ
    have h0 := h (cs.dualRepresentation g φ) hle
    simpa [cs.dualRepresentation_apply] using h0
  · have hle : R ≤ cs.dualStabilizer (cs.dualRepresentation g⁻¹ φ) := by
      intro x hx
      have hgx : g * x * g⁻¹ ∈ cs.dualStabilizer φ := hφ ⟨x, hx, rfl⟩
      rw [cs.mem_dualStabilizer_iff] at hgx ⊢
      calc cs.dualRepresentation x (cs.dualRepresentation g⁻¹ φ)
          = cs.dualRepresentation (x * g⁻¹) φ := (dualRep_mul cs _ _ _).symm
        _ = cs.dualRepresentation (g⁻¹ * (g * x * g⁻¹)) φ := by congr 2; group
        _ = cs.dualRepresentation g⁻¹ (cs.dualRepresentation (g * x * g⁻¹) φ) :=
            dualRep_mul cs _ _ _
        _ = cs.dualRepresentation g⁻¹ φ := by rw [hgx]
    have h0 := h (cs.dualRepresentation g⁻¹ φ) hle
    simpa [cs.dualRepresentation_apply] using h0

theorem geometricRepresentation_mem_parabolicRoots_of_normalizer {R : Subgroup W} {g : W}
    (hg : g ∈ Subgroup.normalizer (R : Set W)) {β : B →₀ ℝ} :
    cs.geometricRepresentation g β ∈ parabolicRoots cs R ↔ β ∈ parabolicRoots cs R := by
  have hmap : Subgroup.map (MulAut.conj g).toMonoidHom R = R := by
    ext w
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (Subgroup.mem_normalizer_iff.mp hg x).mp hx
    · intro hw
      refine ⟨g⁻¹ * w * g, ?_, by group⟩
      have hginv := (Subgroup.mem_normalizer_iff.mp (inv_mem hg) w).mp hw
      simpa using hginv
  have h := geometricRepresentation_mem_parabolicRoots_conj cs g R (β := β)
  rwa [hmap] at h

theorem neg_mem_parabolicRoots_iff {R : Subgroup W} {β : B →₀ ℝ} :
    -β ∈ parabolicRoots cs R ↔ β ∈ parabolicRoots cs R := by
  simp [parabolicRoots]

/-- The `R`-sign pattern of a linear functional `φ`, supported on `parabolicRoots cs R`. -/
noncomputable def signPattern (R : Subgroup W) (φ : Module.Dual ℝ (B →₀ ℝ)) :
    (B →₀ ℝ) → ℤ :=
  fun β ↦ by
    classical
    exact if β ∈ parabolicRoots cs R then rootSign (φ β) else 0

/-- Left action of `g : W` on sign patterns via `(g • C) β = C (g⁻¹ β)`. -/
noncomputable def actSignPattern (g : W) (C : (B →₀ ℝ) → ℤ) : (B →₀ ℝ) → ℤ :=
  fun β ↦ C (cs.geometricRepresentation g⁻¹ β)

theorem actSignPattern_one (C : (B →₀ ℝ) → ℤ) : actSignPattern cs 1 C = C := by
  ext β; simp [actSignPattern]

theorem actSignPattern_mul (g h : W) (C : (B →₀ ℝ) → ℤ) :
    actSignPattern cs (g * h) C = actSignPattern cs g (actSignPattern cs h C) := by
  ext β
  simp [actSignPattern, mul_inv_rev, map_mul]

theorem actSignPattern_signPattern_conj (g : W) (R : Subgroup W) (φ : Module.Dual ℝ (B →₀ ℝ)) :
    actSignPattern cs g (signPattern cs R φ) =
      signPattern cs (Subgroup.map (MulAut.conj g).toMonoidHom R) (cs.dualRepresentation g φ) := by
  ext β
  classical
  simp only [actSignPattern, signPattern, cs.dualRepresentation_apply]
  have hiff : cs.geometricRepresentation g⁻¹ β ∈ parabolicRoots cs R ↔
      β ∈ parabolicRoots cs (Subgroup.map (MulAut.conj g).toMonoidHom R) := by
    have h := geometricRepresentation_mem_parabolicRoots_conj cs g R
      (β := cs.geometricRepresentation g⁻¹ β)
    simpa using h.symm
  simp only [hiff]

theorem actSignPattern_signPattern_normalizer {R : Subgroup W} {g : W}
    (hg : g ∈ Subgroup.normalizer (R : Set W)) (φ : Module.Dual ℝ (B →₀ ℝ)) :
    actSignPattern cs g (signPattern cs R φ) = signPattern cs R (cs.dualRepresentation g φ) := by
  ext β
  classical
  simp only [actSignPattern, signPattern, cs.dualRepresentation_apply]
  have hiff : cs.geometricRepresentation g⁻¹ β ∈ parabolicRoots cs R ↔
      β ∈ parabolicRoots cs R :=
    geometricRepresentation_mem_parabolicRoots_of_normalizer cs (inv_mem hg)
  simp only [hiff]

/-- The set of `R`-chambers `Ch(R) = {σ_R(w • v₀) | w ∈ W}`. -/
noncomputable def parabolicChambers (R : Subgroup W) : Set ((B →₀ ℝ) → ℤ) :=
  Set.range fun w : W ↦ signPattern cs R (cs.dualRepresentation w (baseDualFunctional (B := B)))

theorem signPattern_dualRepresentation_mem_parabolicChambers (R : Subgroup W) (w : W) :
    signPattern cs R (cs.dualRepresentation w (baseDualFunctional (B := B))) ∈
      parabolicChambers cs R :=
  ⟨w, rfl⟩

theorem mem_parabolicChambers_iff {R : Subgroup W} {C : (B →₀ ℝ) → ℤ} :
    C ∈ parabolicChambers cs R ↔
      ∃ w : W, C = signPattern cs R (cs.dualRepresentation w (baseDualFunctional (B := B))) :=
  ⟨fun ⟨w, hw⟩ ↦ ⟨w, hw.symm⟩, fun ⟨w, hw⟩ ↦ ⟨w, hw.symm⟩⟩

theorem parabolicChambers_finite [Finite W] (R : Subgroup W) :
    (parabolicChambers cs R).Finite :=
  Set.finite_range _

theorem actSignPattern_mem_parabolicChambers_conj {R : Subgroup W} {C : (B →₀ ℝ) → ℤ}
    (hC : C ∈ parabolicChambers cs R) (g : W) :
    actSignPattern cs g C ∈ parabolicChambers cs (Subgroup.map (MulAut.conj g).toMonoidHom R) := by
  rcases hC with ⟨w, rfl⟩
  refine ⟨g * w, ?_⟩
  change signPattern cs _ (cs.dualRepresentation (g * w) (baseDualFunctional (B := B))) = _
  rw [actSignPattern_signPattern_conj, dualRep_mul]

theorem actSignPattern_mem_parabolicChambers {R : Subgroup W} {g : W}
    (hg : g ∈ Subgroup.normalizer (R : Set W))
    {C : (B →₀ ℝ) → ℤ} (hC : C ∈ parabolicChambers cs R) :
    actSignPattern cs g C ∈ parabolicChambers cs R := by
  rcases hC with ⟨w, rfl⟩
  refine ⟨g * w, ?_⟩
  change signPattern cs R (cs.dualRepresentation (g * w) (baseDualFunctional (B := B))) = _
  rw [actSignPattern_signPattern_normalizer cs hg, dualRep_mul]

private lemma signPattern_parabolic_eq_of_isMinimalCosetRep_inv (J : Set B) {x : W}
    (hx : cs.IsMinimalCosetRep J x⁻¹) :
    signPattern cs (cs.parabolic J) (cs.dualRepresentation x (baseDualFunctional (B := B))) =
      signPattern cs (cs.parabolic J) (baseDualFunctional (B := B)) := by
  ext β
  classical
  simp only [signPattern]
  split_ifs with hβ
  · rw [mem_parabolicRoots_parabolic_iff] at hβ
    have hpos_map : ∀ v : B →₀ ℝ, 0 < v → v ∈ CoxeterSystem.rootSubspace J →
        0 < cs.geometricRepresentation x⁻¹ v := by
      intro v hv hvJ
      have hsum : v.sum (fun i a ↦ a • Finsupp.single i (1 : ℝ)) = v := by simp
      have hne : v ≠ 0 := hv.ne'
      obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr hne
      have hvi₀ : 0 < v i₀ := lt_of_le_of_ne (hv.le i₀) (Finsupp.mem_support_iff.mp hi₀).symm
      rw [← hsum, map_finsuppSum, Finsupp.sum]
      refine Finset.sum_pos' (fun i hi ↦ ?_) ⟨i₀, hi₀, ?_⟩
      · have hiJ : i ∈ J := (CoxeterSystem.mem_rootSubspace_iff.mp hvJ) i hi
        have hnot : ¬ cs.IsRightDescent x⁻¹ i := cs.isMinimalCosetRep_iff.mp hx i hiJ
        have hroot : 0 < cs.geometricRepresentation x⁻¹ (Finsupp.single i 1) :=
          (cs.geometricRepresentation_single_pos_iff x⁻¹ i).mpr hnot
        rw [map_smul]
        exact smul_nonneg (hv.le i) hroot.le
      · have hi₀J : i₀ ∈ J := (CoxeterSystem.mem_rootSubspace_iff.mp hvJ) i₀ hi₀
        have hnot : ¬ cs.IsRightDescent x⁻¹ i₀ := cs.isMinimalCosetRep_iff.mp hx i₀ hi₀J
        have hroot : 0 < cs.geometricRepresentation x⁻¹ (Finsupp.single i₀ 1) :=
          (cs.geometricRepresentation_single_pos_iff x⁻¹ i₀).mpr hnot
        rw [map_smul]
        exact smul_pos hvi₀ hroot
    rcases cs.pos_or_neg_of_mem_geometricRoots hβ.1 with hpos | hneg
    · rw [cs.dualRepresentation_apply,
        rootSign_pos (baseDualFunctional_apply_pos (hpos_map β hpos hβ.2)),
        rootSign_pos (baseDualFunctional_apply_pos hpos)]
    · have hmβ : -β ∈ CoxeterSystem.rootSubspace J := Submodule.neg_mem _ hβ.2
      have h1 : 0 < baseDualFunctional (cs.geometricRepresentation x⁻¹ (-β)) :=
        baseDualFunctional_apply_pos (hpos_map (-β) (neg_pos.mpr hneg) hmβ)
      have h2 : 0 < baseDualFunctional (-β) := baseDualFunctional_apply_pos (neg_pos.mpr hneg)
      rw [map_neg, map_neg] at h1
      rw [map_neg] at h2
      rw [cs.dualRepresentation_apply, rootSign_neg (by linarith), rootSign_neg (by linarith)]
  · rfl

/-- `R` acts simply transitively on `parabolicChambers cs R` for every parabolic subgroup `R`. -/
theorem parabolicChambers_simply_transitive {R : Subgroup W} (hR : IsParabolic cs R)
    {C₁ C₂ : (B →₀ ℝ) → ℤ} (hC₁ : C₁ ∈ parabolicChambers cs R) (hC₂ : C₂ ∈ parabolicChambers cs R) :
    ∃! a : R, actSignPattern cs a.val C₁ = C₂ := by
  have hstd : ∀ (J : Set B) (D₁ D₂ : (B →₀ ℝ) → ℤ),
      D₁ ∈ parabolicChambers cs (cs.parabolic J) → D₂ ∈ parabolicChambers cs (cs.parabolic J) →
        ∃! a : cs.parabolic J, actSignPattern cs a.val D₁ = D₂ := by
    intro J D₁ D₂ hD₁ hD₂
    have hbase : ∀ D ∈ parabolicChambers cs (cs.parabolic J),
        ∃ a : cs.parabolic J,
          actSignPattern cs a.val
            (signPattern cs (cs.parabolic J) (baseDualFunctional (B := B))) = D := by
      rintro D ⟨w, rfl⟩
      let x' := cs.minimalCosetRep J w⁻¹
      have hx'min : cs.IsMinimalCosetRep J x' := cs.isMinimalCosetRep_minimalCosetRep J w⁻¹
      have ha'mem : x'⁻¹ * w⁻¹ ∈ cs.parabolic J := by
        simpa [x'] using inv_mem (cs.inv_mul_minimalCosetRep_mem J w⁻¹)
      let a : cs.parabolic J := ⟨(x'⁻¹ * w⁻¹)⁻¹, inv_mem ha'mem⟩
      refine ⟨a, ?_⟩
      have hw : w = a.val * x'⁻¹ := by simp [a, mul_assoc]
      have ha_norm : a.val ∈ Subgroup.normalizer (cs.parabolic J : Set W) :=
        Subgroup.le_normalizer a.property
      change actSignPattern cs a.val (signPattern cs (cs.parabolic J) (baseDualFunctional (B :=
          B))) =
        signPattern cs (cs.parabolic J) (cs.dualRepresentation w (baseDualFunctional (B := B)))
      rw [hw, dualRep_mul, ← actSignPattern_signPattern_normalizer cs ha_norm,
        signPattern_parabolic_eq_of_isMinimalCosetRep_inv cs J (by simpa using hx'min)]
    have hfree : ∀ a : cs.parabolic J,
        actSignPattern cs a.val (signPattern cs (cs.parabolic J) (baseDualFunctional (B := B))) =
          signPattern cs (cs.parabolic J) (baseDualFunctional (B := B)) → a = 1 := by
      intro a ha
      ext
      by_contra hne
      obtain ⟨i, hiJ, hdesc⟩ :=
        cs.exists_rightDescent_mem_of_mem_parabolic_of_ne_one (inv_mem a.property)
            (inv_ne_one.mpr hne)
      have heval := congrFun ha (Finsupp.single i 1)
      have ha_norm : a.val ∈ Subgroup.normalizer (cs.parabolic J : Set W) :=
        Subgroup.le_normalizer a.property
      rw [actSignPattern_signPattern_normalizer cs ha_norm] at heval
      have hα : Finsupp.single i (1 : ℝ) ∈ parabolicRoots cs (cs.parabolic J) := by
        rw [mem_parabolicRoots_parabolic_iff]
        exact ⟨cs.single_mem_geometricRoots i, CoxeterSystem.single_mem_rootSubspace hiJ⟩
      classical
      simp only [signPattern, hα, ↓reduceIte, cs.dualRepresentation_apply] at heval
      have hneg : cs.geometricRepresentation a.val⁻¹ (Finsupp.single i 1) < 0 :=
        (cs.geometricRepresentation_single_neg_iff a.val⁻¹ i).mpr hdesc
      have h1 : baseDualFunctional (cs.geometricRepresentation a.val⁻¹
          (Finsupp.single i 1)) < 0 := by
        have hp := baseDualFunctional_apply_pos (neg_pos.mpr hneg)
        rw [map_neg] at hp
        linarith
      have h2 : 0 < baseDualFunctional (Finsupp.single i (1 : ℝ)) :=
        baseDualFunctional_apply_pos
          (cs.mem_posGeometricRoots.mp (cs.single_mem_posGeometricRoots i)).2
      rw [rootSign_neg h1, rootSign_pos h2] at heval
      omega
    obtain ⟨a₁, rfl⟩ := hbase D₁ hD₁
    obtain ⟨a₂, rfl⟩ := hbase D₂ hD₂
    refine ⟨a₂ * a₁⁻¹, ?_, ?_⟩
    · dsimp only
      rw [Subgroup.coe_mul, Subgroup.coe_inv, actSignPattern_mul,
        ← actSignPattern_mul cs a₁.val⁻¹, inv_mul_cancel,
        actSignPattern_one]
    · intro b hb
      have hfix : actSignPattern cs (a₂⁻¹ * b * a₁ : cs.parabolic J).val
          (signPattern cs (cs.parabolic J) (baseDualFunctional (B := B))) =
          signPattern cs (cs.parabolic J) (baseDualFunctional (B := B)) := by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, actSignPattern_mul, hb]
        rw [← actSignPattern_mul, inv_mul_cancel, actSignPattern_one]
      have h1 := hfree (a₂⁻¹ * b * a₁) hfix
      calc b = a₂ * (a₂⁻¹ * b * a₁) * a₁⁻¹ := by group
        _ = a₂ * 1 * a₁⁻¹ := by rw [h1]
        _ = a₂ * a₁⁻¹ := by group
  rcases hR with ⟨u, J, rfl⟩
  have hconj : ∀ D ∈
      parabolicChambers cs (Subgroup.map (MulAut.conj u).toMonoidHom (cs.parabolic J)),
      actSignPattern cs u⁻¹ D ∈ parabolicChambers cs (cs.parabolic J) := by
    rintro D ⟨w, rfl⟩
    refine ⟨u⁻¹ * w, ?_⟩
    have hmap : Subgroup.map (MulAut.conj u⁻¹).toMonoidHom
        (Subgroup.map (MulAut.conj u).toMonoidHom (cs.parabolic J)) = cs.parabolic J := by
      ext x
      simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa [mul_assoc] using hy
      · intro hx; exact ⟨u * x * u⁻¹, ⟨x, hx, rfl⟩, by group⟩
    change signPattern cs (cs.parabolic J)
        (cs.dualRepresentation (u⁻¹ * w) (baseDualFunctional (B := B))) = _
    rw [actSignPattern_signPattern_conj, hmap, dualRep_mul]
  obtain ⟨b, hb, huniq⟩ :=
    hstd J (actSignPattern cs u⁻¹ C₁) (actSignPattern cs u⁻¹ C₂) (hconj C₁ hC₁) (hconj C₂ hC₂)
  refine ⟨⟨u * b.val * u⁻¹, ⟨b.val, b.property, rfl⟩⟩, ?_, ?_⟩
  · calc actSignPattern cs (u * b.val * u⁻¹) C₁
        = actSignPattern cs u (actSignPattern cs b.val (actSignPattern cs u⁻¹ C₁)) := by
            rw [actSignPattern_mul, actSignPattern_mul]
      _ = actSignPattern cs u (actSignPattern cs u⁻¹ C₂) := by rw [hb]
      _ = C₂ := by rw [← actSignPattern_mul, mul_inv_cancel, actSignPattern_one]
  · intro a ha
    have ha' : u⁻¹ * a.val * u ∈ cs.parabolic J := by
      rcases a.property with ⟨x, hx, hxe⟩
      have hxe' : u * x * u⁻¹ = a.val := hxe
      have : u⁻¹ * a.val * u = x := by rw [← hxe']; group
      rwa [this]
    have hact : actSignPattern cs (⟨u⁻¹ * a.val * u, ha'⟩ : cs.parabolic J).val
        (actSignPattern cs u⁻¹ C₁) =
        actSignPattern cs u⁻¹ C₂ := by
      calc actSignPattern cs (u⁻¹ * a.val * u) (actSignPattern cs u⁻¹ C₁)
          = actSignPattern cs u⁻¹
              (actSignPattern cs a.val (actSignPattern cs u (actSignPattern cs u⁻¹ C₁))) := by
              rw [actSignPattern_mul, actSignPattern_mul]
        _ = actSignPattern cs u⁻¹ (actSignPattern cs a.val C₁) := by
              rw [← actSignPattern_mul cs u, mul_inv_cancel, actSignPattern_one]
        _ = actSignPattern cs u⁻¹ C₂ := by rw [ha]
    have heq := congrArg Subtype.val (huniq ⟨u⁻¹ * a.val * u, ha'⟩ hact)
    ext
    dsimp only at heq ⊢
    calc a.val = u * (u⁻¹ * a.val * u) * u⁻¹ := by group
      _ = u * b.val * u⁻¹ := by rw [heq]

/-- Chamber projection `proj_R(φ, C)`: uses `rootSign (φ β)` where `φ β ≠ 0` and falls back to `C β`
where `φ β = 0`, supported on `parabolicRoots cs R`. -/
noncomputable def chamberProj (R : Subgroup W) (φ : Module.Dual ℝ (B →₀ ℝ))
    (C : (B →₀ ℝ) → ℤ) : (B →₀ ℝ) → ℤ :=
  fun β ↦ by
    classical
    exact if β ∈ parabolicRoots cs R then
      if φ β ≠ 0 then rootSign (φ β) else C β
    else 0

theorem exists_small_pos_perturbation [Finite W]
    (φ₁ φ₂ : Module.Dual ℝ (B →₀ ℝ)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ β ∈ cs.geometricRoots,
      rootSign ((φ₁ + ε • φ₂) β) = if φ₁ β ≠ 0 then rootSign (φ₁ β) else rootSign (φ₂ β) := by
  classical
  have hfin : cs.geometricRoots.Finite := by
    have hpos : cs.posGeometricRoots.Finite :=
      (cs.titsCone_eq_univ_tfae.out 1 3).mp (inferInstance : Finite W)
    rw [cs.geometricRoots_eq_pos_union_neg]
    refine hpos.union ?_
    have hneg : cs.negGeometricRoots = Neg.neg '' cs.posGeometricRoots := by
      ext β
      simp only [Set.mem_image]
      exact ⟨fun h ↦ ⟨-β, cs.neg_mem_posGeometricRoots_iff.mpr h, neg_neg β⟩,
        fun ⟨γ, hγ, hγβ⟩ ↦ hγβ ▸ cs.neg_mem_negGeometricRoots_iff.mpr hγ⟩
    rw [hneg]
    exact hpos.image _
  let S : Finset (B →₀ ℝ) := hfin.toFinset.filter fun β ↦ φ₁ β ≠ 0 ∧ φ₂ β ≠ 0
  let ε : ℝ := if hS : S.Nonempty then
    (S.inf' hS fun β ↦ |φ₁ β| / |φ₂ β|) / 2 else 1
  have hεpos : 0 < ε := by
    dsimp only [ε]
    split_ifs with hS
    · have hmin : 0 < S.inf' hS fun β ↦ |φ₁ β| / |φ₂ β| := by
        rw [Finset.lt_inf'_iff]
        intro β hβ
        have hβ' := (Finset.mem_filter.mp hβ).2
        exact div_pos (abs_pos.mpr hβ'.1) (abs_pos.mpr hβ'.2)
      linarith
    · norm_num
  refine ⟨ε, hεpos, fun β hβ ↦ ?_⟩
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  by_cases h1 : φ₁ β = 0
  · simp [h1, rootSign_mul_pos hεpos]
  · simp only [h1, ne_eq, not_false_eq_true, ↓reduceIte]
    by_cases h2 : φ₂ β = 0
    · simp [h2]
    · have hβS : β ∈ S := Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hβ, h1, h2⟩
      have hle : ε ≤ (|φ₁ β| / |φ₂ β|) / 2 := by
        dsimp only [ε]
        have hne : S.Nonempty := ⟨β, hβS⟩
        simp only [hne, ↓reduceDIte]
        exact div_le_div_of_nonneg_right (Finset.inf'_le _ hβS) (by norm_num)
      have hlt : |ε * φ₂ β| < |φ₁ β| := by
        rw [abs_mul, abs_of_pos hεpos]
        have h2pos : 0 < |φ₂ β| := abs_pos.mpr h2
        have h1pos : 0 < |φ₁ β| := abs_pos.mpr h1
        have hmul : ε * |φ₂ β| ≤ |φ₁ β| / 2 := by
          calc ε * |φ₂ β| ≤ ((|φ₁ β| / |φ₂ β|) / 2) * |φ₂ β| :=
                mul_le_mul_of_nonneg_right hle h2pos.le
            _ = |φ₁ β| / 2 := by field_simp
        linarith
      rcases lt_or_gt_of_ne h1 with hneg | hpos
      · have hsum : φ₁ β + ε * φ₂ β < 0 := by
          have := (abs_lt.mp hlt).2
          rw [abs_of_neg hneg] at this
          linarith
        rw [rootSign_neg hsum, rootSign_neg hneg]
      · have hsum : 0 < φ₁ β + ε * φ₂ β := by
          have := (abs_lt.mp hlt).1
          rw [abs_of_pos hpos] at this
          linarith
        rw [rootSign_pos hsum, rootSign_pos hpos]

theorem signPattern_eq_parabolicChamber_of_ne_zero [Finite W] (R : Subgroup W)
    {χ : Module.Dual ℝ (B →₀ ℝ)} (hχ : ∀ β ∈ cs.geometricRoots, χ β ≠ 0) :
    ∃ z : W, signPattern cs R χ =
      signPattern cs R (cs.dualRepresentation z (baseDualFunctional (B := B))) := by
  have hmem : χ ∈ cs.titsCone := by
    rw [cs.titsCone_eq_univ_iff_finite.mpr inferInstance]
    trivial
  obtain ⟨z, hz⟩ := cs.mem_titsCone.mp hmem
  have hzopen : χ ∈ cs.openChamber z := by
    rw [cs.mem_openChamber_iff]
    intro i
    have hle : 0 ≤ χ (cs.geometricRepresentation z (Finsupp.single i 1)) :=
      cs.mem_chamber_iff.mp hz i
    have hne : χ (cs.geometricRepresentation z (Finsupp.single i 1)) ≠ 0 :=
      hχ _ ((cs.geometricRepresentation_apply_mem_geometricRoots_iff z).mpr
        (cs.single_mem_geometricRoots i))
    exact lt_of_le_of_ne hle hne.symm
  have hbaseopen : cs.dualRepresentation z (baseDualFunctional (B := B)) ∈ cs.openChamber z := by
    rw [cs.openChamber_def]
    exact ⟨baseDualFunctional (B := B), baseDualFunctional_mem_openFundamentalChamber cs, rfl⟩
  refine ⟨z, ?_⟩
  ext β
  classical
  simp only [signPattern]
  split_ifs with hβ
  · have hpos_same : ∀ γ ∈ cs.posGeometricRoots, rootSign (χ γ) =
        rootSign (cs.dualRepresentation z (baseDualFunctional (B := B)) γ) := by
      intro γ hγ
      by_cases hinv : γ ∈ cs.rootInversions z
      · have h1 := cs.apply_lt_zero_of_mem_openChamber_of_mem_rootInversions hzopen hinv
        have h2 := cs.apply_lt_zero_of_mem_openChamber_of_mem_rootInversions hbaseopen hinv
        rw [rootSign_neg h1, rootSign_neg h2]
      · have h1 := cs.apply_pos_of_mem_openChamber_of_notMem_rootInversions hzopen hγ hinv
        have h2 := cs.apply_pos_of_mem_openChamber_of_notMem_rootInversions hbaseopen hγ hinv
        rw [rootSign_pos h1, rootSign_pos h2]
    rcases cs.pos_or_neg_of_mem_geometricRoots hβ.1 with hpos | hneg
    · exact hpos_same β (cs.mem_posGeometricRoots.mpr ⟨hβ.1, hpos⟩)
    · have h := hpos_same (-β)
        (cs.neg_mem_posGeometricRoots_iff.mpr (cs.mem_negGeometricRoots.mpr ⟨hβ.1, hneg⟩))
      rw [map_neg, map_neg, rootSign_neg_val, rootSign_neg_val] at h
      omega
  · rfl

theorem chamberProj_mem_parabolicChambers [Finite W] (R : Subgroup W) (φ : Module.Dual ℝ (B →₀ ℝ))
    {C : (B →₀ ℝ) → ℤ} (hC : C ∈ parabolicChambers cs R) :
    chamberProj cs R φ C ∈ parabolicChambers cs R := by
  rcases hC with ⟨w, rfl⟩
  obtain ⟨ε, -, hε⟩ :=
    exists_small_pos_perturbation cs φ (cs.dualRepresentation w (baseDualFunctional (B := B)))
  have hne : ∀ β ∈ cs.geometricRoots,
      (φ + ε • cs.dualRepresentation w (baseDualFunctional (B := B))) β ≠ 0 := by
    intro β hβ
    have hs := hε β hβ
    intro h0
    rw [h0, rootSign_zero] at hs
    split_ifs at hs with hφ
    · exact hφ (rootSign_eq_zero_iff.mp hs.symm)
    · have hne' : cs.dualRepresentation w (baseDualFunctional (B := B)) β ≠ 0 := by
        rw [cs.dualRepresentation_apply]
        have hγ := (cs.geometricRepresentation_apply_mem_geometricRoots_iff w⁻¹).mpr hβ
        rcases cs.pos_or_neg_of_mem_geometricRoots hγ with hp | hn
        · exact (baseDualFunctional_apply_pos hp).ne'
        · have := baseDualFunctional_apply_pos (neg_pos.mpr hn)
          rw [map_neg] at this
          linarith
      exact hne' (rootSign_eq_zero_iff.mp hs.symm)
  obtain ⟨z, hz⟩ := signPattern_eq_parabolicChamber_of_ne_zero cs R hne
  refine ⟨z, ?_⟩
  change signPattern cs R (cs.dualRepresentation z (baseDualFunctional (B := B))) = _
  rw [← hz]
  ext β
  classical
  simp only [signPattern, chamberProj]
  by_cases hβ : β ∈ parabolicRoots cs R
  · simp only [hβ, ↓reduceIte]
    exact hε β hβ.1
  · simp [hβ]

theorem chamberProj_normalizer_equiv {R : Subgroup W} {g : W}
    (hg : g ∈ Subgroup.normalizer (R : Set W))
    (φ : Module.Dual ℝ (B →₀ ℝ)) (C : (B →₀ ℝ) → ℤ) :
    chamberProj cs R (cs.dualRepresentation g φ) (actSignPattern cs g C) =
      actSignPattern cs g (chamberProj cs R φ C) := by
  ext β
  classical
  simp only [chamberProj, actSignPattern, cs.dualRepresentation_apply]
  have hiff : cs.geometricRepresentation g⁻¹ β ∈ parabolicRoots cs R ↔
      β ∈ parabolicRoots cs R :=
    geometricRepresentation_mem_parabolicRoots_of_normalizer cs (inv_mem hg)
  simp only [hiff]

theorem chamberProj_idem (R : Subgroup W) (φ : Module.Dual ℝ (B →₀ ℝ)) (C : (B →₀ ℝ) → ℤ) :
    chamberProj cs R φ (chamberProj cs R φ C) = chamberProj cs R φ C := by
  ext β
  classical
  simp only [chamberProj]
  by_cases hβ : β ∈ parabolicRoots cs R
  · simp only [hβ, ↓reduceIte]
    split_ifs <;> rfl
  · simp [hβ]

theorem chamberProj_comp_eq_perturbation [Finite W] (R : Subgroup W)
    (φ₁ φ₂ : Module.Dual ℝ (B →₀ ℝ)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ C : (B →₀ ℝ) → ℤ,
      chamberProj cs R (φ₁ + ε • φ₂) C = chamberProj cs R φ₁ (chamberProj cs R φ₂ C) := by
  obtain ⟨ε, hεpos, hε⟩ := exists_small_pos_perturbation cs φ₁ φ₂
  refine ⟨ε, hεpos, fun C ↦ ?_⟩
  ext β
  classical
  simp only [chamberProj]
  by_cases hβ : β ∈ parabolicRoots cs R
  · simp only [hβ, ↓reduceIte]
    have hs := hε β hβ.1
    by_cases h1 : φ₁ β = 0
    · simp only [h1, ne_eq, not_true_eq_false, ↓reduceIte] at hs ⊢
      have hval : (φ₁ + ε • φ₂) β = ε * φ₂ β := by simp [h1]
      rw [hval]
      by_cases h2 : φ₂ β = 0
      · simp [h2]
      · have hmul : ε * φ₂ β ≠ 0 := mul_ne_zero hεpos.ne' h2
        simp only [hmul, h2, not_false_eq_true, ↓reduceIte, rootSign_mul_pos hεpos]
    · simp only [h1, ne_eq, not_false_eq_true, ↓reduceIte] at hs ⊢
      have hne : (φ₁ + ε • φ₂) β ≠ 0 := by
        intro h0
        rw [h0, rootSign_zero] at hs
        exact h1 (rootSign_eq_zero_iff.mp hs.symm)
      simp only [hne, not_false_eq_true, ↓reduceIte, hs]
  · simp [hβ]

theorem chamberProj_absorb (R : Subgroup W) {φ₁ φ₂ : Module.Dual ℝ (B →₀ ℝ)}
    (h : ∀ β ∈ parabolicRoots cs R, φ₁ β = 0 → φ₂ β = 0) (C : (B →₀ ℝ) → ℤ) :
    chamberProj cs R φ₁ (chamberProj cs R φ₂ C) = chamberProj cs R φ₁ C := by
  ext β
  classical
  simp only [chamberProj]
  by_cases hβ : β ∈ parabolicRoots cs R
  · simp only [hβ, ↓reduceIte]
    by_cases h1 : φ₁ β = 0
    · simp [h1, h β hβ h1]
    · simp [h1]
  · simp [hβ]


theorem parabolicRoots_mono {R₁ R₂ : Subgroup W} (h : R₁ ≤ R₂) :
    parabolicRoots cs R₁ ⊆ parabolicRoots cs R₂ :=
  fun _ hβ ↦ ⟨hβ.1, fun φ hφ ↦ hβ.2 φ (h.trans hφ)⟩

theorem finite_geometricRoots [Finite W] : cs.geometricRoots.Finite := by
  have hpos : cs.posGeometricRoots.Finite :=
    (cs.titsCone_eq_univ_tfae.out 1 3).mp (inferInstance : Finite W)
  rw [cs.geometricRoots_eq_pos_union_neg]
  refine hpos.union ?_
  have hneg : cs.negGeometricRoots = Neg.neg '' cs.posGeometricRoots := by
    ext β
    simp only [Set.mem_image]
    exact ⟨fun h ↦ ⟨-β, cs.neg_mem_posGeometricRoots_iff.mpr h, neg_neg β⟩,
      fun ⟨γ, hγ, hγβ⟩ ↦ hγβ ▸ cs.neg_mem_negGeometricRoots_iff.mpr hγ⟩
  rw [hneg]
  exact hpos.image _

theorem actSignPattern_apply (g : W) (C : (B →₀ ℝ) → ℤ) (β : B →₀ ℝ) :
    actSignPattern cs g C β = C (cs.geometricRepresentation g⁻¹ β) := by rfl

theorem signPattern_of_mem {R : Subgroup W} {φ : Module.Dual ℝ (B →₀ ℝ)} {β : B →₀ ℝ}
    (hβ : β ∈ parabolicRoots cs R) : signPattern cs R φ β = rootSign (φ β) := by
  classical
  simp [signPattern, hβ]

theorem signPattern_of_notMem {R : Subgroup W} {φ : Module.Dual ℝ (B →₀ ℝ)} {β : B →₀ ℝ}
    (hβ : β ∉ parabolicRoots cs R) : signPattern cs R φ β = 0 := by
  classical
  simp [signPattern, hβ]

theorem chamberProj_of_mem_ne {R : Subgroup W} {φ : Module.Dual ℝ (B →₀ ℝ)}
    {C : (B →₀ ℝ) → ℤ} {β : B →₀ ℝ} (hβ : β ∈ parabolicRoots cs R) (hφ : φ β ≠ 0) :
    chamberProj cs R φ C β = rootSign (φ β) := by
  classical
  simp [chamberProj, hβ, hφ]

theorem chamberProj_of_mem_eq {R : Subgroup W} {φ : Module.Dual ℝ (B →₀ ℝ)}
    {C : (B →₀ ℝ) → ℤ} {β : B →₀ ℝ} (hβ : β ∈ parabolicRoots cs R) (hφ : φ β = 0) :
    chamberProj cs R φ C β = C β := by
  classical
  simp [chamberProj, hβ, hφ]

theorem chamberProj_of_notMem {R : Subgroup W} {φ : Module.Dual ℝ (B →₀ ℝ)}
    {C : (B →₀ ℝ) → ℤ} {β : B →₀ ℝ} (hβ : β ∉ parabolicRoots cs R) :
    chamberProj cs R φ C β = 0 := by
  classical
  simp [chamberProj, hβ]

end ChamberProjection

end PaperLib.Coxeter
