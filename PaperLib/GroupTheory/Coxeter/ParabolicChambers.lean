module

public import PaperLib.GroupTheory.Coxeter.ParabolicProjection

import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Group

/-!
# Parabolic Fixed-Chamber Counts and Chamber Stars

Building on the parabolic closure, root subsystems, relative chambers, and Tits chamber
projections from `PaperLib.GroupTheory.Coxeter.ParabolicProjection`, this module defines the
parabolic fixed-chamber count `τ(P, q)` and fixed-chamber sum `f(P, Q)`, proves their basic
invariance properties, and analyzes the fixed sets of projected chamber actions
`C ↦ chamberProj cs R φ (r • C)` via chamber stars and simple transitivity.

## Main declarations

* `PaperLib.Coxeter.parabolicFixedCount`: the fixed-chamber count `τ(P, q)` of a subgroup `P ≤ W`
  and an element `q: W`.
* `PaperLib.Coxeter.parabolicFixedSum`: the sum `f(P, Q) = ∑ q ∈ Q, τ(P, q)`.
* `PaperLib.Coxeter.parabolicFixedCount_parabolicCore`: `τ(H(P, q), q) = τ(P, q)`.
* `PaperLib.Coxeter.parabolicFixedCount_conj`, `PaperLib.Coxeter.parabolicFixedSum_conj`:
  conjugation invariance of `τ` and `f`.
* `PaperLib.Coxeter.starChambers`, `PaperLib.Coxeter.fixedProjChambers`: chamber stars and
  fixed-projection chamber sets.
* `PaperLib.Coxeter.fixedProjChambers_structure`: emptiness criterion and simple transitivity of
  `C_{Q₀}(r)` on `fixedProjChambers cs R φ r`.
* `PaperLib.Coxeter.card_fixedProjChambers`,
  `PaperLib.Coxeter.card_fixedChambers_eq_parabolicFixedCount`: cardinality evaluations in terms of
  `parabolicFixedCount`.

* D. Blessenohl, C. Hohlweg, M. Schocker (2005), *A symmetry of the descent algebra of a finite
  Coxeter group*, Adv. Math. 193(2), 416--437, Section 3.
*
:
  * `PaperLib.Coxeter.parabolicFixedCount`,
    `PaperLib.Coxeter.parabolicFixedSum`.
  *
    `PaperLib.Coxeter.parabolicFixedCount_parabolicCore`,
    `PaperLib.Coxeter.parabolicFixedCount_conj`, `PaperLib.Coxeter.parabolicFixedSum_conj`.
  * `PaperLib.Coxeter.starChambers`,
    `PaperLib.Coxeter.fixedProjChambers`.
  * `PaperLib.Coxeter.starChambers_eq_orbit`,
    `PaperLib.Coxeter.fixedProjChambers_structure`, `PaperLib.Coxeter.card_fixedProjChambers`,
    `PaperLib.Coxeter.card_fixedChambers_eq_parabolicFixedCount`.
-/

public section

namespace PaperLib.Coxeter

section FixedChamberCounts

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private lemma dualRep_mul (u v : W) (φ : Module.Dual ℝ (B →₀ ℝ)) :
    cs.dualRepresentation (u * v) φ =
      cs.dualRepresentation u (cs.dualRepresentation v φ) := by
  rw [map_mul, mul_apply_eq_comp]

/-- The **parabolic fixed-chamber count** `τ(P, q)` of a subgroup `P ≤ W` and element `q : W`:
equals `|C_P(q)|` when `H(P, q) ⊓ P(q) = ⊥` and `0` otherwise. -/
noncomputable def parabolicFixedCount (P : Subgroup W) (q : W) : ℕ := by
  classical
  exact if parabolicCore P q ⊓ parabolicClosure cs {q} = ⊥ then
    Nat.card {a : P // a.val * q = q * a.val}
  else 0

@[simp]
theorem parabolicFixedCount_of_eq_bot {P : Subgroup W} {q : W}
    (h : parabolicCore P q ⊓ parabolicClosure cs {q} = ⊥) :
    parabolicFixedCount cs P q = Nat.card {a : P // a.val * q = q * a.val} := by
  classical
  simp [parabolicFixedCount, h]

@[simp]
theorem parabolicFixedCount_of_ne_bot {P : Subgroup W} {q : W}
    (h : parabolicCore P q ⊓ parabolicClosure cs {q} ≠ ⊥) :
    parabolicFixedCount cs P q = 0 := by
  classical
  simp [parabolicFixedCount, h]

/-- The **parabolic fixed-chamber sum** `f(P, Q) = ∑ q ∈ Q, τ(P, q)`. -/
noncomputable def parabolicFixedSum [Finite W] (P Q : Subgroup W) : ℕ := by
  classical
  let _ := Fintype.ofFinite Q
  exact ∑ q : Q, parabolicFixedCount cs P q.val

theorem parabolicFixedSum_eq_sum [Finite W] (P Q : Subgroup W) [Fintype Q] :
    parabolicFixedSum cs P Q = ∑ q : Q, parabolicFixedCount cs P q.val := by
  classical
  dsimp only [parabolicFixedSum]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext q
  simp

/-- `τ(P, q)` depends only on the parabolic core `H(P, q)`. -/
@[simp]
theorem parabolicFixedCount_parabolicCore (P : Subgroup W) (q : W) :
    parabolicFixedCount cs (parabolicCore P q) q = parabolicFixedCount cs P q := by
  classical
  simp only [parabolicFixedCount,
    parabolicCore_eq_self_of_mem_normalizer (mem_normalizer_parabolicCore P q)]
  split_ifs with h
  · refine Nat.card_congr ?_
    exact
      { toFun := fun ⟨⟨a, ha⟩, hcomm⟩ ↦ ⟨⟨a, parabolicCore_le P q ha⟩, hcomm⟩
        invFun := fun ⟨⟨a, ha⟩, hcomm⟩ ↦ ⟨⟨a, mem_parabolicCore_iff.mpr fun k ↦ by
          have hcomm_z : q ^ (-k) * a * q ^ k = a := by
            have hz : Commute a (q ^ k) := Commute.zpow_right hcomm k
            calc q ^ (-k) * a * q ^ k = q ^ (-k) * (a * q ^ k) := by rw [mul_assoc]
              _ = q ^ (-k) * (q ^ k * a) := by rw [hz.eq]
              _ = a := by rw [← mul_assoc, zpow_neg, inv_mul_cancel, one_mul]
          rwa [hcomm_z]⟩, hcomm⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  · rfl

/-- Conjugation invariance of `parabolicFixedCount`. -/
theorem parabolicFixedCount_conj (g : W) (P : Subgroup W) (q : W) :
    parabolicFixedCount cs (Subgroup.map (MulAut.conj g).toMonoidHom P) (g * q * g⁻¹) =
      parabolicFixedCount cs P q := by
  classical
  simp only [parabolicFixedCount]
  have hcl : parabolicClosure cs {g * q * g⁻¹} =
      Subgroup.map (MulAut.conj g).toMonoidHom (parabolicClosure cs {q}) := by
    have hset : ({g * q * g⁻¹} : Set W) = (fun a ↦ g * a * g⁻¹) '' {q} := by simp
    rw [hset, parabolicClosure_map_conj]
  have hcore := parabolicCore_map_conj g P q
  have hbot : parabolicCore (Subgroup.map (MulAut.conj g).toMonoidHom P) (g * q * g⁻¹) ⊓
      parabolicClosure cs {g * q * g⁻¹} = ⊥ ↔
      parabolicCore P q ⊓ parabolicClosure cs {q} = ⊥ := by
    rw [hcore, hcl]
    constructor
    · intro h
      ext w
      simp only [Subgroup.mem_inf, Subgroup.mem_bot]
      constructor
      · rintro ⟨hw1, hw2⟩
        have hgw : g * w * g⁻¹ ∈
            Subgroup.map (MulAut.conj g).toMonoidHom (parabolicCore P q) ⊓
              Subgroup.map (MulAut.conj g).toMonoidHom (parabolicClosure cs {q}) :=
          ⟨⟨w, hw1, rfl⟩, ⟨w, hw2, rfl⟩⟩
        rw [h, Subgroup.mem_bot] at hgw
        have h1 := congrArg (fun t ↦ g⁻¹ * t * g) hgw
        simpa [mul_assoc] using h1
      · rintro rfl
        exact ⟨one_mem _, one_mem _⟩
    · intro h
      ext w
      simp only [Subgroup.mem_inf, Subgroup.mem_bot]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, hxy⟩⟩
        have hxy' : x = y := by
          have h1 := congrArg (fun t ↦ g⁻¹ * t * g) hxy
          simpa [MulAut.conj_apply, mul_assoc] using h1.symm
        subst hxy'
        have hxbot : x ∈ parabolicCore P q ⊓ parabolicClosure cs {q} := ⟨hx, hy⟩
        rw [h, Subgroup.mem_bot] at hxbot
        simp [hxbot]
      · rintro rfl
        exact ⟨one_mem _, one_mem _⟩
  by_cases h1 : parabolicCore (Subgroup.map (MulAut.conj g).toMonoidHom P) (g * q * g⁻¹) ⊓
      parabolicClosure cs {g * q * g⁻¹} = ⊥
  · have h2 : parabolicCore P q ⊓ parabolicClosure cs {q} = ⊥ := hbot.mp h1
    simp only [h1, h2, ↓reduceIte]
    refine Nat.card_congr ?_
    exact
      { toFun := fun ⟨⟨a, ha⟩, hcomm⟩ ↦
          ⟨⟨g⁻¹ * a * g, by
            rcases ha with ⟨x, hx, hxe⟩
            have hxe' : g * x * g⁻¹ = a := hxe
            have : g⁻¹ * a * g = x := by rw [← hxe']; group
            rwa [this]⟩, by
            dsimp only
            calc g⁻¹ * a * g * q = g⁻¹ * (a * (g * q * g⁻¹)) * g := by group
              _ = g⁻¹ * ((g * q * g⁻¹) * a) * g := by rw [hcomm]
              _ = q * (g⁻¹ * a * g) := by group⟩
        invFun := fun ⟨⟨a, ha⟩, hcomm⟩ ↦
          ⟨⟨g * a * g⁻¹, ⟨a, ha, rfl⟩⟩, by
            dsimp only
            calc g * a * g⁻¹ * (g * q * g⁻¹) = g * (a * q) * g⁻¹ := by group
              _ = g * (q * a) * g⁻¹ := by rw [hcomm]
              _ = g * q * g⁻¹ * (g * a * g⁻¹) := by group⟩
        left_inv := fun ⟨⟨a, _⟩, _⟩ ↦ by ext; dsimp only; group
        right_inv := fun ⟨⟨a, _⟩, _⟩ ↦ by ext; dsimp only; group }
  · have h2 : parabolicCore P q ⊓ parabolicClosure cs {q} ≠ ⊥ := mt hbot.mpr h1
    simp only [h1, h2, ↓reduceIte]

/-- Conjugation invariance of `parabolicFixedSum`. -/
theorem parabolicFixedSum_conj [Finite W] (g : W) (P Q : Subgroup W) :
    parabolicFixedSum cs (Subgroup.map (MulAut.conj g).toMonoidHom P)
      (Subgroup.map (MulAut.conj g).toMonoidHom Q) = parabolicFixedSum cs P Q := by
  classical
  let _ := Fintype.ofFinite Q
  let _ := Fintype.ofFinite (Subgroup.map (MulAut.conj g).toMonoidHom Q)
  dsimp only [parabolicFixedSum]
  let e : Q ≃ Subgroup.map (MulAut.conj g).toMonoidHom Q :=
    { toFun := fun q ↦ ⟨g * q.val * g⁻¹, ⟨q.val, q.property, rfl⟩⟩
      invFun := fun q ↦ ⟨g⁻¹ * q.val * g, by
        rcases q.property with ⟨x, hx, hxe⟩
        have hxe' : g * x * g⁻¹ = q.val := hxe
        have : g⁻¹ * q.val * g = x := by rw [← hxe']; group
        rwa [this]⟩
      left_inv := fun q ↦ by ext; dsimp only; group
      right_inv := fun q ↦ by ext; dsimp only; group }
  exact (Fintype.sum_equiv e (fun q ↦ parabolicFixedCount cs P q.val)
    (fun q ↦ parabolicFixedCount cs (Subgroup.map (MulAut.conj g).toMonoidHom P) q.val)
    (fun q ↦ (parabolicFixedCount_conj cs g P q.val).symm)).symm

/-- The star of `ψ` in `Ch(R)`: chambers fixed by `chamberProj cs R ψ`. -/
def starChambers (R : Subgroup W) (ψ : Module.Dual ℝ (B →₀ ℝ)) :
    Set ((B →₀ ℝ) → ℤ) :=
  {C ∈ parabolicChambers cs R | chamberProj cs R ψ C = C}

theorem mem_starChambers_iff {R : Subgroup W} {ψ : Module.Dual ℝ (B →₀ ℝ)}
    {C : (B →₀ ℝ) → ℤ} :
    C ∈ starChambers cs R ψ ↔ C ∈ parabolicChambers cs R ∧ chamberProj cs R ψ C = C :=
  Iff.rfl

/-- Chambers `C ∈ Ch(R)` fixed by the composed map `C ↦ chamberProj cs R φ (r • C)`. -/
def fixedProjChambers (R : Subgroup W) (φ : Module.Dual ℝ (B →₀ ℝ)) (r : W) :
    Set ((B →₀ ℝ) → ℤ) :=
  {C ∈ parabolicChambers cs R | chamberProj cs R φ (actSignPattern cs r C) = C}

theorem mem_fixedProjChambers_iff {R : Subgroup W} {φ : Module.Dual ℝ (B →₀ ℝ)} {r : W}
    {C : (B →₀ ℝ) → ℤ} :
    C ∈ fixedProjChambers cs R φ r ↔
      C ∈ parabolicChambers cs R ∧ chamberProj cs R φ (actSignPattern cs r C) = C :=
  Iff.rfl

theorem chamberProj_zero_of_mem {R : Subgroup W} {C : (B →₀ ℝ) → ℤ}
    (hC : C ∈ parabolicChambers cs R) : chamberProj cs R 0 C = C := by
  rcases (mem_parabolicChambers_iff cs).mp hC with ⟨w, rfl⟩
  ext β
  by_cases hβ : β ∈ parabolicRoots cs R
  · rw [chamberProj_of_mem_eq cs hβ rfl]
  · rw [chamberProj_of_notMem cs hβ, signPattern_of_notMem cs hβ]

/-- Iterated small perturbation along the finite `r`-orbit `{r^j • φ | j < k}` for `k ≥ 1`. -/
private lemma exists_orbit_functional [Finite W] {R : Subgroup W}
    (φ : Module.Dual ℝ (B →₀ ℝ)) {r : W} (hr : r ∈ Subgroup.normalizer (R : Set W))
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ ψ : Module.Dual ℝ (B →₀ ℝ),
      (∀ β ∈ cs.geometricRoots,
        (ψ β = 0 ↔ ∀ j < k, cs.dualRepresentation (r ^ j) φ β = 0) ∧
        ∀ j < k, (∀ i < j, cs.dualRepresentation (r ^ i) φ β = 0) →
          cs.dualRepresentation (r ^ j) φ β ≠ 0 →
            rootSign (ψ β) = rootSign (cs.dualRepresentation (r ^ j) φ β)) ∧
      (∀ C : (B →₀ ℝ) → ℤ,
        (fun X ↦ chamberProj cs R φ (actSignPattern cs r X))^[k] C =
          chamberProj cs R ψ (actSignPattern cs (r ^ k) C)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction n with
  | zero =>
    refine ⟨φ, fun β _ ↦ ⟨?_, ?_⟩, fun C ↦ ?_⟩
    · simp
    · intro j hj _ _
      have hj0 : j = 0 := by omega
      subst hj0
      simp
    · simp
  | succ n ih =>
    obtain ⟨ψ, hψ_sign, hψ_iter⟩ := ih
    let φ' := cs.dualRepresentation (r ^ (1 + n)) φ
    obtain ⟨ε, hεpos, hε⟩ := exists_small_pos_perturbation cs ψ φ'
    refine ⟨ψ + ε • φ', fun β hβ ↦ ⟨?_, ?_⟩, fun C ↦ ?_⟩
    · have hs := hε β hβ
      have h0 := (hψ_sign β hβ).1
      constructor
      · intro hsum j hj
        rw [hsum, rootSign_zero] at hs
        have hψ0 : ψ β = 0 := by
          by_contra hne
          split_ifs at hs with hne'
          · exact hne (rootSign_eq_zero_iff.mp hs.symm)
          · exact hne' hne
        have hφ'0 : φ' β = 0 := by
          split_ifs at hs with hne
          · exact absurd hψ0 hne
          · exact rootSign_eq_zero_iff.mp hs.symm
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact h0.mp hψ0 j hlt
        · exact hφ'0
      · intro hall
        have hψ0 : ψ β = 0 := h0.mpr fun j hj ↦ hall j (by omega)
        have hφ'0 : φ' β = 0 := hall (1 + n) (by omega)
        simp [hψ0, hφ'0]
    · intro j hj hprev hne
      have hs := hε β hβ
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · have hψne : ψ β ≠ 0 := fun h0 ↦ hne ((hψ_sign β hβ).1.mp h0 j hlt)
        rw [hs]
        split_ifs
        exact (hψ_sign β hβ).2 j hlt hprev hne
      · have hψ0 : ψ β = 0 := (hψ_sign β hβ).1.mpr fun i hi ↦ hprev i hi
        rw [hs]
        split_ifs with hne'
        · exact absurd hψ0 hne'
        · rfl
    · rw [← add_assoc, Function.iterate_succ_apply, hψ_iter]
      have hrk : r ^ (1 + n) ∈ Subgroup.normalizer (R : Set W) := pow_mem hr (1 + n)
      rw [← chamberProj_normalizer_equiv cs hrk, ← actSignPattern_mul, ← pow_succ]
      ext β
      by_cases hβ : β ∈ parabolicRoots cs R
      · have hs := hε β ((mem_parabolicRoots_iff cs).mp hβ).1
        by_cases h1 : ψ β = 0
        · have hval : (ψ + ε • φ') β = ε * φ' β := by simp [h1]
          rw [chamberProj_of_mem_eq cs hβ h1]
          by_cases h2 : φ' β = 0
          · have hval0 : (ψ + ε • φ') β = 0 := by rw [hval, h2, mul_zero]
            rw [chamberProj_of_mem_eq cs hβ h2, chamberProj_of_mem_eq cs hβ hval0]
          · have hvalne : (ψ + ε • φ') β ≠ 0 := by rw [hval]; exact mul_ne_zero hεpos.ne' h2
            rw [chamberProj_of_mem_ne cs hβ h2, chamberProj_of_mem_ne cs hβ hvalne, hval,
              rootSign_mul_pos hεpos]
        · have hvalne : (ψ + ε • φ') β ≠ 0 := by
            intro h0
            rw [h0, rootSign_zero] at hs
            split_ifs at hs with hne
            · exact h1 (rootSign_eq_zero_iff.mp hs.symm)
            · exact hne h1
          rw [chamberProj_of_mem_ne cs hβ h1, chamberProj_of_mem_ne cs hβ hvalne, hs]
          split_ifs with hne
          · rfl
          · exact absurd h1 hne
      · rw [chamberProj_of_notMem cs hβ, chamberProj_of_notMem cs hβ]

/-- LRB reduction: `fixedProjChambers cs R φ r = fixedProjChambers cs R ψ r` for a functional `ψ`
whose vanishing locus on `Φ_R` equals `Φ_{H(Q₀, r)}`. -/
private lemma exists_core_functional_eq_fixedProjChambers [Finite W] {R : Subgroup W}
    (hR : IsParabolic cs R) (φ : Module.Dual ℝ (B →₀ ℝ)) {r : W}
    (hr : r ∈ Subgroup.normalizer (R : Set W)) :
    ∃ ψ : Module.Dual ℝ (B →₀ ℝ),
      cs.dualStabilizer ψ ⊓ R = parabolicCore (cs.dualStabilizer φ ⊓ R) r ∧
      (∀ β ∈ parabolicRoots cs R,
        ψ β = 0 ↔ β ∈ parabolicRoots cs (parabolicCore (cs.dualStabilizer φ ⊓ R) r)) ∧
      fixedProjChambers cs R φ r = fixedProjChambers cs R ψ r := by
  let m := orderOf r
  have hmpos : 0 < m := orderOf_pos r
  have hm1 : 1 ≤ m := hmpos
  obtain ⟨ψ, hψ_sign, hψ_iter⟩ := exists_orbit_functional cs φ hr m hm1
  have hrm : r ^ m = 1 := pow_orderOf_eq_one r
  have hzero_iff : ∀ β ∈ parabolicRoots cs R,
      ψ β = 0 ↔ β ∈ parabolicRoots cs (parabolicCore (cs.dualStabilizer φ ⊓ R) r) := by
    intro β hβ
    rw [(hψ_sign β ((mem_parabolicRoots_iff cs).mp hβ).1).1]
    have hH_par : IsParabolic cs (parabolicCore (cs.dualStabilizer φ ⊓ R) r) :=
      isParabolic_parabolicCore cs
        (isParabolic_inf cs ((isParabolic_iff_exists_dualStabilizer cs).mpr ⟨φ, rfl⟩) hR) r
    have hcore_eq : ∀ w : W, w ∈ parabolicCore (cs.dualStabilizer φ ⊓ R) r ↔
        w ∈ R ∧ ∀ j < m, w ∈ cs.dualStabilizer (cs.dualRepresentation (r ^ j) φ) := by
      intro w
      rw [mem_parabolicCore_iff]
      constructor
      · intro hw
        refine ⟨by simpa using (hw 0).2, fun j _ ↦ ?_⟩
        rw [cs.dualStabilizer_dualRepresentation]
        refine ⟨r ^ (-(j : ℤ)) * w * r ^ (j : ℤ), (hw j).1, ?_⟩
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, zpow_natCast, zpow_neg]
        group
      · rintro ⟨hwR, hall⟩ k
        have hmod : (k % (m : ℤ)).toNat < m := by
          have hmZ : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hmpos
          have h1 := Int.emod_nonneg k hmZ.ne'
          have h2 := Int.emod_lt_of_pos k hmZ
          omega
        have hpow_eq : r ^ k = r ^ (k % (m : ℤ)).toNat := by
          have hdiv : k = (m : ℤ) * (k / (m : ℤ)) + k % (m : ℤ) := (Int.mul_ediv_add_emod k m).symm
          have hnn : 0 ≤ k % (m : ℤ) := Int.emod_nonneg k (Int.natCast_pos.mpr hmpos).ne'
          conv_lhs => rw [hdiv, zpow_add, zpow_mul, zpow_natCast, hrm, one_zpow, one_mul]
          rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
        have hpow_neg : r ^ (-k) = (r ^ (k % (m : ℤ)).toNat)⁻¹ := by
          rw [zpow_neg, hpow_eq]
        constructor
        · have hj := hall (k % (m : ℤ)).toNat hmod
          rw [cs.dualStabilizer_dualRepresentation] at hj
          rcases hj with ⟨x, hx, hxe⟩
          have hxe' : r ^ (k % (m : ℤ)).toNat * x * (r ^ (k % (m : ℤ)).toNat)⁻¹ = w := hxe
          have : r ^ (-k) * w * r ^ k = x := by
            rw [hpow_neg, hpow_eq, ← hxe']; group
          rwa [this]
        · have hrk : r ^ (-k) ∈ Subgroup.normalizer (R : Set W) := zpow_mem hr (-k)
          have hmem := (Subgroup.mem_normalizer_iff.mp hrk w).mp hwR
          simpa [zpow_neg] using hmem
    have hroots_eq : parabolicRoots cs (parabolicCore (cs.dualStabilizer φ ⊓ R) r) =
        parabolicRoots cs R ∩ ⋂ j : Fin m,
          parabolicRoots cs (cs.dualStabilizer (cs.dualRepresentation (r ^ j.val) φ)) := by
      have hsub : parabolicCore (cs.dualStabilizer φ ⊓ R) r =
          R ⊓ ⨅ j : Fin m, cs.dualStabilizer (cs.dualRepresentation (r ^ j.val) φ) := by
        ext w
        simp only [hcore_eq, Subgroup.mem_inf, Subgroup.mem_iInf, Fin.forall_iff]
      rw [hsub, parabolicRoots_inf cs hR (isParabolic_iInf cs _ fun j ↦
        (isParabolic_iff_exists_dualStabilizer cs).mpr ⟨_, rfl⟩)]
      congr 1
      -- `Φ_{⨅ j, P_j} = ⋂ j, Φ_{P_j}` by induction on `Fin m` or direct reflection check
      ext γ
      simp only [Set.mem_iInter]
      constructor
      · intro hγ j
        exact parabolicRoots_mono cs (iInf_le _ j) hγ
      · intro hall
        have hγ0 : γ ∈ cs.geometricRoots := ((mem_parabolicRoots_iff cs).mp (hall ⟨0, hmpos⟩)).1
        obtain ⟨u, i, rfl⟩ := cs.mem_geometricRoots.mp hγ0
        have href : u * cs.simple i * u⁻¹ ∈
            ⨅ j : Fin m, cs.dualStabilizer (cs.dualRepresentation (r ^ j.val) φ) := by
          rw [Subgroup.mem_iInf]
          intro j
          have hj := hall j
          rw [parabolicRoots_dualStabilizer] at hj
          have h0 : cs.dualRepresentation (r ^ j.val) φ
              (cs.geometricRepresentation u (Finsupp.single i 1)) = 0 := hj.2
          rw [cs.mem_dualStabilizer_iff]
          have hsi : cs.dualRepresentation (cs.simple i)
              (cs.dualRepresentation u⁻¹ (cs.dualRepresentation (r ^ j.val) φ)) =
              cs.dualRepresentation u⁻¹ (cs.dualRepresentation (r ^ j.val) φ) := by
            rw [cs.dualRepresentation_simple_eq_self_iff, cs.mem_wallStabilizerSet,
              cs.dualRepresentation_apply, inv_inv]
            exact h0
          calc cs.dualRepresentation (u * cs.simple i * u⁻¹)
                (cs.dualRepresentation (r ^ j.val) φ)
              = cs.dualRepresentation u (cs.dualRepresentation (cs.simple i)
                  (cs.dualRepresentation u⁻¹ (cs.dualRepresentation (r ^ j.val) φ))) := by
                  rw [mul_assoc, dualRep_mul, dualRep_mul]
            _ = cs.dualRepresentation u
                  (cs.dualRepresentation u⁻¹ (cs.dualRepresentation (r ^ j.val) φ)) := by rw [hsi]
            _ = cs.dualRepresentation (r ^ j.val) φ :=
                  Representation.self_inv_apply cs.dualRepresentation u _
        obtain ⟨χ, hχ⟩ := (isParabolic_iff_exists_dualStabilizer cs).mp
          (isParabolic_iInf cs _ fun j : Fin m ↦
            (isParabolic_iff_exists_dualStabilizer cs).mpr ⟨_, rfl⟩)
        rw [hχ, parabolicRoots_dualStabilizer]
        rw [hχ] at href
        refine ⟨hγ0, ?_⟩
        rw [cs.mem_dualStabilizer_iff] at href
        have hsi : cs.dualRepresentation (cs.simple i) (cs.dualRepresentation u⁻¹ χ) =
            cs.dualRepresentation u⁻¹ χ := by
          calc cs.dualRepresentation (cs.simple i) (cs.dualRepresentation u⁻¹ χ)
              = cs.dualRepresentation (cs.simple i * u⁻¹) χ := (dualRep_mul cs _ _ _).symm
            _ = cs.dualRepresentation (u⁻¹ * (u * cs.simple i * u⁻¹)) χ := by congr 2; group
            _ = cs.dualRepresentation u⁻¹
                  (cs.dualRepresentation (u * cs.simple i * u⁻¹) χ) := dualRep_mul cs _ _ _
            _ = cs.dualRepresentation u⁻¹ χ := by rw [href]
        simpa [cs.mem_wallStabilizerSet, cs.dualRepresentation_apply] using
          cs.dualRepresentation_simple_eq_self_iff.mp hsi
    rw [hroots_eq]
    simp only [Set.mem_inter_iff, hβ, true_and, Set.mem_iInter, parabolicRoots_dualStabilizer,
      Set.mem_sep_iff, ((mem_parabolicRoots_iff cs).mp hβ).1, true_and, Fin.forall_iff]
  have hstab_eq : cs.dualStabilizer ψ ⊓ R = parabolicCore (cs.dualStabilizer φ ⊓ R) r := by
    have h1 : IsParabolic cs (cs.dualStabilizer ψ ⊓ R) :=
      isParabolic_inf cs ((isParabolic_iff_exists_dualStabilizer cs).mpr ⟨ψ, rfl⟩) hR
    have h2 : IsParabolic cs (parabolicCore (cs.dualStabilizer φ ⊓ R) r) :=
      isParabolic_parabolicCore cs
        (isParabolic_inf cs ((isParabolic_iff_exists_dualStabilizer cs).mpr ⟨φ, rfl⟩) hR) r
    -- Equal root systems inside `Φ_R` implies equal parabolic subgroups!
    have hroots : parabolicRoots cs (cs.dualStabilizer ψ ⊓ R) =
        parabolicRoots cs (parabolicCore (cs.dualStabilizer φ ⊓ R) r) := by
      rw [parabolicRoots_inf cs ((isParabolic_iff_exists_dualStabilizer cs).mpr ⟨ψ, rfl⟩) hR,
        parabolicRoots_dualStabilizer]
      ext β
      simp only [Set.mem_inter_iff, Set.mem_sep_iff]
      constructor
      · rintro ⟨⟨_, h0⟩, hβR⟩
        exact (hzero_iff β hβR).mp h0
      · intro hβH
        have hβR : β ∈ parabolicRoots cs R :=
          parabolicRoots_mono cs ((parabolicCore_le _ r).trans inf_le_right) hβH
        exact ⟨⟨((mem_parabolicRoots_iff cs).mp hβR).1, (hzero_iff β hβR).mpr hβH⟩, hβR⟩
    -- Wait: if `P, Q` are parabolic with `Φ_P = Φ_Q`, then `P = Q`!
    -- Proof: `P` is generated by reflections `t_β` for `β ∈ Φ_P` (since `P = u W_J u⁻¹`).
    have hgen : ∀ {P Q : Subgroup W}, IsParabolic cs P → IsParabolic cs Q →
        parabolicRoots cs P ⊆ parabolicRoots cs Q → P ≤ Q := by
      intro P Q hP hQ hsub
      rcases (isParabolic_iff cs).mp hP with ⟨u, J, rfl⟩
      obtain ⟨χ, rfl⟩ := (isParabolic_iff_exists_dualStabilizer cs).mp hQ
      rw [Subgroup.map_le_iff_le_comap, cs.parabolic_le_iff]
      intro i hiJ
      have hroot : cs.geometricRepresentation u (Finsupp.single i 1) ∈
          parabolicRoots cs (Subgroup.map (MulAut.conj u).toMonoidHom (cs.parabolic J)) := by
        rw [geometricRepresentation_mem_parabolicRoots_conj, mem_parabolicRoots_parabolic_iff]
        exact ⟨cs.single_mem_geometricRoots i, CoxeterSystem.single_mem_rootSubspace hiJ⟩
      have hrootQ := hsub hroot
      rw [parabolicRoots_dualStabilizer] at hrootQ
      change u * cs.simple i * u⁻¹ ∈ cs.dualStabilizer χ
      rw [cs.mem_dualStabilizer_iff]
      have hsi : cs.dualRepresentation (cs.simple i) (cs.dualRepresentation u⁻¹ χ) =
          cs.dualRepresentation u⁻¹ χ := by
        rw [cs.dualRepresentation_simple_eq_self_iff, cs.mem_wallStabilizerSet,
          cs.dualRepresentation_apply, inv_inv]
        exact hrootQ.2
      calc cs.dualRepresentation (u * cs.simple i * u⁻¹) χ
          = cs.dualRepresentation u
              (cs.dualRepresentation (cs.simple i) (cs.dualRepresentation u⁻¹ χ)) := by
              rw [mul_assoc, dualRep_mul, dualRep_mul]
        _ = cs.dualRepresentation u (cs.dualRepresentation u⁻¹ χ) := by rw [hsi]
        _ = χ := Representation.self_inv_apply cs.dualRepresentation u χ
    exact le_antisymm (hgen h1 h2 hroots.le) (hgen h2 h1 hroots.symm.le)
  have hcomp_left : ∀ C, chamberProj cs R ψ (chamberProj cs R φ C) = chamberProj cs R ψ C := by
    intro C
    refine chamberProj_absorb cs R (fun β hβ hψ0 ↦ ?_) C
    have h0 := (hψ_sign β ((mem_parabolicRoots_iff cs).mp hβ).1).1.mp hψ0 0 hmpos
    simpa using h0
  have hcomp_right : ∀ C,
      chamberProj cs R φ (chamberProj cs R (cs.dualRepresentation r ψ) C) =
        chamberProj cs R ψ C := by
    intro C
    ext β
    by_cases hβ : β ∈ parabolicRoots cs R
    · have hβgeo : β ∈ cs.geometricRoots := ((mem_parabolicRoots_iff cs).mp hβ).1
      by_cases hφ0 : φ β = 0
      · rw [chamberProj_of_mem_eq cs hβ hφ0]
        have hβ' : cs.geometricRepresentation r⁻¹ β ∈ cs.geometricRoots :=
          (cs.geometricRepresentation_apply_mem_geometricRoots_iff r⁻¹).mpr hβgeo
        by_cases hψ0 : ψ β = 0
        · have hrψ0 : cs.dualRepresentation r ψ β = 0 := by
            rw [cs.dualRepresentation_apply, (hψ_sign _ hβ').1]
            intro j hj
            have hall := (hψ_sign β hβgeo).1.mp hψ0
            have hact : cs.dualRepresentation (r ^ j) φ (cs.geometricRepresentation r⁻¹ β) =
                cs.dualRepresentation (r ^ (j + 1)) φ β := by
              conv_rhs => rw [pow_succ', dualRep_mul, cs.dualRepresentation_apply]
            rw [hact]
            by_cases hjm : j + 1 < m
            · exact hall (j + 1) hjm
            · have heq : j + 1 = m := by omega
              rw [heq, hrm]
              simpa using hφ0
          rw [chamberProj_of_mem_eq cs hβ hrψ0, chamberProj_of_mem_eq cs hβ hψ0]
        · -- Pick the least `j < m` with `(r^j • φ) β ≠ 0`; since `φ β = 0`, `1 ≤ j`.
          classical
          have hex : ∃ j, j < m ∧ cs.dualRepresentation (r ^ j) φ β ≠ 0 := by
            by_contra h
            push Not at h
            exact hψ0 ((hψ_sign β hβgeo).1.mpr h)
          let j₀ := Nat.find hex
          have hj₀_spec := Nat.find_spec hex
          have hj₀_min : ∀ i < j₀, cs.dualRepresentation (r ^ i) φ β = 0 := by
            intro i hi
            by_contra hne
            exact Nat.find_min hex hi ⟨lt_trans hi hj₀_spec.1, hne⟩
          have hj₀_pos : 1 ≤ j₀ := by
            by_contra hlt
            have hj0 : j₀ = 0 := by omega
            have hne : cs.dualRepresentation (r ^ j₀) φ β ≠ 0 := hj₀_spec.2
            rw [hj0, pow_zero] at hne
            exact hne (by simpa using hφ0)
          have hstep : ∀ i < j₀ - 1,
              cs.dualRepresentation (r ^ i) φ (cs.geometricRepresentation r⁻¹ β) = 0 := by
            intro i hi
            have hact : cs.dualRepresentation (r ^ i) φ (cs.geometricRepresentation r⁻¹ β) =
                cs.dualRepresentation (r ^ (i + 1)) φ β := by
              conv_rhs => rw [pow_succ', dualRep_mul, cs.dualRepresentation_apply]
            rw [hact]
            exact hj₀_min (i + 1) (by omega)
          have hstep_ne : cs.dualRepresentation (r ^ (j₀ - 1)) φ
              (cs.geometricRepresentation r⁻¹ β) ≠ 0 := by
            have hact : cs.dualRepresentation (r ^ (j₀ - 1)) φ (cs.geometricRepresentation r⁻¹ β) =
                cs.dualRepresentation (r ^ j₀) φ β := by
              have heq : j₀ = (j₀ - 1) + 1 := by omega
              conv_rhs => rw [heq, pow_succ', dualRep_mul, cs.dualRepresentation_apply]
            rw [hact]
            exact hj₀_spec.2
          have hrψ_ne : cs.dualRepresentation r ψ β ≠ 0 := by
            rw [cs.dualRepresentation_apply]
            intro h0
            exact hstep_ne ((hψ_sign _ hβ').1.mp h0 (j₀ - 1) (by omega))
          rw [chamberProj_of_mem_ne cs hβ hrψ_ne, chamberProj_of_mem_ne cs hβ hψ0]
          rw [cs.dualRepresentation_apply,
            (hψ_sign _ hβ').2 (j₀ - 1) (by omega) hstep hstep_ne,
            (hψ_sign β hβgeo).2 j₀ hj₀_spec.1 hj₀_min hj₀_spec.2]
          congr 1
          have heq : j₀ = (j₀ - 1) + 1 := by omega
          conv_rhs => rw [heq, pow_succ', dualRep_mul, cs.dualRepresentation_apply]
      · have hψ_ne : ψ β ≠ 0 := by
          intro h0
          have h := (hψ_sign β hβgeo).1.mp h0 0 hmpos
          exact hφ0 (by simpa using h)
        rw [chamberProj_of_mem_ne cs hβ hφ0, chamberProj_of_mem_ne cs hβ hψ_ne]
        have hsign := (hψ_sign β hβgeo).2 0 hmpos (fun _ hi ↦ absurd hi (Nat.not_lt_zero _))
          (by simpa using hφ0)
        simpa using hsign.symm
    · rw [chamberProj_of_notMem cs hβ, chamberProj_of_notMem cs hβ]
  refine ⟨ψ, hstab_eq, hzero_iff, ?_⟩
  ext C
  simp only [fixedProjChambers, Set.mem_sep_iff]
  refine and_congr_right fun _ ↦ ⟨fun hfix ↦ ?_, fun hfix ↦ ?_⟩
  · have hiter : (fun X ↦ chamberProj cs R φ (actSignPattern cs r X))^[m] C = C :=
      Function.iterate_fixed hfix m
    rw [hψ_iter, hrm, actSignPattern_one] at hiter
    calc chamberProj cs R ψ (actSignPattern cs r C)
        = chamberProj cs R ψ (chamberProj cs R φ (actSignPattern cs r C)) :=
            (hcomp_left _).symm
      _ = chamberProj cs R ψ C := by rw [hfix]
      _ = C := hiter
  · have hstar : chamberProj cs R ψ C = C := by
      calc chamberProj cs R ψ C
          = chamberProj cs R ψ (chamberProj cs R ψ (actSignPattern cs r C)) := by rw [hfix]
        _ = chamberProj cs R ψ (actSignPattern cs r C) := chamberProj_idem cs R ψ _
        _ = C := hfix
    calc chamberProj cs R φ (actSignPattern cs r C)
        = chamberProj cs R φ (actSignPattern cs r (chamberProj cs R ψ C)) := by rw [hstar]
      _ = chamberProj cs R φ
            (chamberProj cs R (cs.dualRepresentation r ψ) (actSignPattern cs r C)) := by
            rw [chamberProj_normalizer_equiv cs hr]
      _ = chamberProj cs R ψ (actSignPattern cs r C) := hcomp_right _
      _ = C := hfix

/-- If `ψ' ∈ cs.chamber w` is strictly positive on `cs.posGeometricRoots \ Φ_{W_J}`, then
`w ∈ cs.parabolic J`. -/
private lemma mem_parabolic_of_mem_chamber_of_pos_outside (J : Set B)
    {ψ' : Module.Dual ℝ (B →₀ ℝ)} {w : W} (hw : ψ' ∈ cs.chamber w)
    (hpos : ∀ β ∈ cs.posGeometricRoots, β ∉ parabolicRoots cs (cs.parabolic J) → 0 < ψ' β) :
    w ∈ cs.parabolic J := by
  induction hn : cs.length w generalizing w ψ' with
  | zero =>
    rw [cs.length_eq_zero_iff.mp hn]
    exact one_mem _
  | succ n ih =>
    have hw1 : w ≠ 1 := mt cs.length_eq_zero_iff.mpr (by omega)
    obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one hw1
    have hinv : Finsupp.single i (1 : ℝ) ∈ cs.rootInversions w := by
      rw [cs.mem_rootInversions]
      refine ⟨cs.single_mem_posGeometricRoots i, ?_⟩
      rw [cs.geometricRepresentation_single_mem_negGeometricRoots_iff]
      exact cs.isRightDescent_inv_iff.mpr hi
    have hle : ψ' (Finsupp.single i 1) ≤ 0 :=
      cs.apply_le_zero_of_mem_chamber_of_mem_rootInversions hw hinv
    have hrootJ : Finsupp.single i (1 : ℝ) ∈ parabolicRoots cs (cs.parabolic J) := by
      by_contra hnot
      exact not_lt_of_ge hle (hpos _ (cs.single_mem_posGeometricRoots i) hnot)
    have hiJ : i ∈ J := by
      have hsub := (mem_parabolicRoots_parabolic_iff cs J).mp hrootJ
      have hsupp := CoxeterSystem.mem_rootSubspace_iff.mp hsub.2 i
      exact hsupp (Finsupp.mem_support_iff.mpr (by simp))
    let w' := cs.simple i * w
    have hw'_len : cs.length w' = n := by
      have hlen := cs.isLeftDescent_iff.mp hi
      change cs.length w' + 1 = cs.length w at hlen
      omega
    have hw'_ch : cs.dualRepresentation (cs.simple i) ψ' ∈ cs.chamber w' := by
      have h1 : cs.chamber w' = cs.dualRepresentation (cs.simple i) '' cs.chamber w :=
        cs.chamber_mul (cs.simple i) w
      rw [h1]
      exact ⟨ψ', hw, rfl⟩
    have hw'_pos : ∀ β ∈ cs.posGeometricRoots, β ∉ parabolicRoots cs (cs.parabolic J) →
        0 < cs.dualRepresentation (cs.simple i) ψ' β := by
      intro β hβpos hβnot
      rw [cs.dualRepresentation_apply, cs.inv_simple, cs.geometricRepresentation_simple]
      have hβne : β ≠ Finsupp.single i 1 := fun heq ↦ hβnot (heq ▸ hrootJ)
      have hmaps := (cs.bijOn_simple_posGeometricRoots_sdiff i).mapsTo ⟨hβpos, hβne⟩
      have hnotJ : M.geometricReflection i β ∉ parabolicRoots cs (cs.parabolic J) := by
        intro hmem
        have hsi_norm : cs.simple i ∈ Subgroup.normalizer (cs.parabolic J : Set W) :=
          Subgroup.le_normalizer (cs.simple_mem_parabolic hiJ)
        have hback :=
          (geometricRepresentation_mem_parabolicRoots_of_normalizer cs hsi_norm).mp
            (by simpa [cs.geometricRepresentation_simple] using hmem)
        exact hβnot hback
      exact hpos _ hmaps.1 hnotJ
    have hw'_mem : w' ∈ cs.parabolic J := ih hw'_ch hw'_pos hw'_len
    have hw_eq : w = cs.simple i * w' := by simp [w']
    exact hw_eq ▸ mul_mem (cs.simple_mem_parabolic hiJ) hw'_mem

/-- `starChambers cs R ψ` is a single orbit of `H = cs.dualStabilizer ψ ⊓ R`. -/
theorem starChambers_eq_orbit [Finite W] {R : Subgroup W} (hR : IsParabolic cs R)
    (ψ : Module.Dual ℝ (B →₀ ℝ)) :
    ∃ C₀ ∈ starChambers cs R ψ,
      ∀ C, C ∈ starChambers cs R ψ ↔
        ∃ h : (cs.dualStabilizer ψ ⊓ R : Subgroup W), actSignPattern cs h.val C₀ = C := by
  -- Prove first for standard parabolics `cs.parabolic J`.
  have hstd : ∀ (J : Set B) (ψ' : Module.Dual ℝ (B →₀ ℝ)),
      ∃ C₀ ∈ starChambers cs (cs.parabolic J) ψ',
        ∀ C, C ∈ starChambers cs (cs.parabolic J) ψ' ↔
          ∃ h : (cs.dualStabilizer ψ' ⊓ cs.parabolic J : Subgroup W),
            actSignPattern cs h.val C₀ = C := by
    intro J ψ'
    obtain ⟨φ₀, hφ₀⟩ := cs.fundamentalFace_nonempty J
    obtain ⟨hφ₀c, hφ₀w⟩ := cs.mem_fundamentalFace.mp hφ₀
    have hφ₀stab : cs.dualStabilizer φ₀ = cs.parabolic J := by
      rw [cs.dualStabilizer_eq_parabolic hφ₀c, hφ₀w]
    obtain ⟨ε, hεpos, hε⟩ := exists_small_pos_perturbation cs φ₀ ψ'
    let η := φ₀ + ε • ψ'
    have hη_pos_out : ∀ β ∈ cs.posGeometricRoots,
        β ∉ parabolicRoots cs (cs.parabolic J) → 0 < η β := by
      intro β hβpos hβnot
      have hφ₀ne : φ₀ β ≠ 0 := by
        intro h0
        apply hβnot
        rw [← hφ₀stab, parabolicRoots_dualStabilizer]
        exact ⟨(cs.mem_posGeometricRoots.mp hβpos).1, h0⟩
      have hφ₀pos : 0 < φ₀ β := lt_of_le_of_ne
        (cs.apply_nonneg_of_mem_fundamentalChamber_of_pos hφ₀c
          (cs.mem_posGeometricRoots.mp hβpos).2)
        hφ₀ne.symm
      have hs := hε β (cs.mem_posGeometricRoots.mp hβpos).1
      split_ifs at hs
      rw [rootSign_pos hφ₀pos] at hs
      by_contra hle
      push Not at hle
      rcases lt_or_eq_of_le hle with hlt | heq
      · rw [rootSign_neg hlt] at hs; omega
      · rw [heq, rootSign_zero] at hs; omega
    have hη_mem : η ∈ cs.titsCone := by
      rw [cs.titsCone_eq_univ_iff_finite.mpr inferInstance]; trivial
    obtain ⟨b, hb⟩ := cs.mem_titsCone.mp hη_mem
    have hbJ : b ∈ cs.parabolic J := mem_parabolic_of_mem_chamber_of_pos_outside cs J hb hη_pos_out
    let χ := cs.dualRepresentation b⁻¹ η
    have hχc : χ ∈ cs.fundamentalChamber := by
      rw [cs.mem_fundamentalChamber]
      intro i
      simpa [χ, cs.dualRepresentation_apply] using cs.mem_chamber_iff.mp hb i
    have hη_stab : cs.dualStabilizer η = cs.dualStabilizer ψ' ⊓ cs.parabolic J := by
      have hsub_le : cs.dualStabilizer η ≤ cs.parabolic J := by
        intro w hw
        have hηw : η ∈ cs.chamber (w * b) := by
          rw [cs.chamber_mul]
          refine ⟨η, hb, ?_⟩
          exact cs.mem_dualStabilizer_iff.mp hw
        have hwbJ : w * b ∈ cs.parabolic J :=
          mem_parabolic_of_mem_chamber_of_pos_outside cs J hηw hη_pos_out
        have : w = (w * b) * b⁻¹ := by group
        exact this ▸ mul_mem hwbJ (inv_mem hbJ)
      ext w
      simp only [Subgroup.mem_inf, cs.mem_dualStabilizer_iff]
      constructor
      · intro hw
        have hwJ : w ∈ cs.parabolic J := hsub_le (cs.mem_dualStabilizer_iff.mpr hw)
        have hwφ₀ : cs.dualRepresentation w φ₀ = φ₀ :=
          cs.mem_dualStabilizer_iff.mp (hφ₀stab.symm ▸ hwJ)
        have hlin : φ₀ + ε • cs.dualRepresentation w ψ' = φ₀ + ε • ψ' := by
          simpa [η, map_add, map_smul, hwφ₀] using hw
        have hsm : ε • cs.dualRepresentation w ψ' = ε • ψ' := add_left_cancel hlin
        exact ⟨(smul_right_inj hεpos.ne').mp hsm, hwJ⟩
      · rintro ⟨hwψ', hwJ⟩
        have hwφ₀ : cs.dualRepresentation w φ₀ = φ₀ :=
          cs.mem_dualStabilizer_iff.mp (hφ₀stab.symm ▸ hwJ)
        simp [η, map_add, map_smul, hwφ₀, hwψ']
    have hη_eq_bχ : η = cs.dualRepresentation b χ := by
      simp [χ]
    let C₀ := signPattern cs (cs.parabolic J)
      (cs.dualRepresentation b (baseDualFunctional (B := B)))
    have hC₀_star : C₀ ∈ starChambers cs (cs.parabolic J) ψ' := by
      refine ⟨signPattern_dualRepresentation_mem_parabolicChambers cs (cs.parabolic J) b, ?_⟩
      ext β
      by_cases hβ : β ∈ parabolicRoots cs (cs.parabolic J)
      · have hφ₀0 : φ₀ β = 0 := by
          have h := hβ
          rw [← hφ₀stab, parabolicRoots_dualStabilizer] at h
          exact h.2
        have hηβ : η β = ε * ψ' β := by simp [η, hφ₀0]
        by_cases hψ0 : ψ' β = 0
        · rw [chamberProj_of_mem_eq cs hβ hψ0]
        · rw [chamberProj_of_mem_ne cs hβ hψ0]
          dsimp only [C₀]
          rw [signPattern_of_mem cs hβ, cs.dualRepresentation_apply]
          have hγ : cs.geometricRepresentation b⁻¹ β ∈ cs.geometricRoots :=
            (cs.geometricRepresentation_apply_mem_geometricRoots_iff b⁻¹).mpr
              ((mem_parabolicRoots_iff cs).mp hβ).1
          rcases cs.pos_or_neg_of_mem_geometricRoots hγ with hp | hn
          · have hχnn : 0 ≤ χ (cs.geometricRepresentation b⁻¹ β) :=
              cs.apply_nonneg_of_mem_fundamentalChamber_of_pos hχc hp
            have hηnn : 0 ≤ η β := by simpa [χ, cs.dualRepresentation_apply] using hχnn
            have hψpos : 0 < ψ' β := by
              rw [hηβ] at hηnn
              have hnn : 0 ≤ ψ' β := nonneg_of_mul_nonneg_right hηnn hεpos
              exact lt_of_le_of_ne hnn (Ne.symm hψ0)
            rw [rootSign_pos hψpos, rootSign_pos (baseDualFunctional_apply_pos hp)]
          · have hχnp : 0 ≤ χ (-cs.geometricRepresentation b⁻¹ β) :=
              cs.apply_nonneg_of_mem_fundamentalChamber_of_pos hχc (neg_pos.mpr hn)
            rw [map_neg] at hχnp
            have hηnp : η β ≤ 0 := by
              have : η β = χ (cs.geometricRepresentation b⁻¹ β) := by
                simp [χ, cs.dualRepresentation_apply]
              linarith
            have hψneg : ψ' β < 0 := by
              rw [hηβ] at hηnp
              have hle : ψ' β ≤ 0 := nonpos_of_mul_nonpos_right hηnp hεpos
              exact lt_of_le_of_ne hle hψ0
            have hbase : baseDualFunctional (cs.geometricRepresentation b⁻¹ β) < 0 := by
              have hp := baseDualFunctional_apply_pos (neg_pos.mpr hn)
              rw [map_neg] at hp; linarith
            rw [rootSign_neg hψneg, rootSign_neg hbase]
      · dsimp only [C₀]
        rw [chamberProj_of_notMem cs hβ, signPattern_of_notMem cs hβ]
    refine ⟨C₀, hC₀_star, fun C ↦ ⟨fun hC ↦ ?_, ?_⟩⟩
    · obtain ⟨a, ha, -⟩ := parabolicChambers_simply_transitive cs (isParabolic_parabolic cs J)
        hC₀_star.1 hC.1
      have hwJ : a.val * b ∈ cs.parabolic J := mul_mem a.property hbJ
      let w := a.val * b
      have hCw : C = signPattern cs (cs.parabolic J)
          (cs.dualRepresentation w (baseDualFunctional (B := B))) := by
        rw [← ha]
        have ha_norm : a.val ∈ Subgroup.normalizer (cs.parabolic J : Set W) :=
          Subgroup.le_normalizer a.property
        dsimp only [C₀, w]
        rw [actSignPattern_signPattern_normalizer cs ha_norm, dualRep_mul]
      have hηw : η ∈ cs.chamber w := by
        rw [cs.mem_chamber_iff]
        intro i
        by_contra hlt
        push Not at hlt
        let β := -cs.geometricRepresentation w (Finsupp.single i 1)
        have hβroot : β ∈ cs.geometricRoots :=
          cs.neg_mem_geometricRoots_iff.mpr
            ((cs.geometricRepresentation_apply_mem_geometricRoots_iff w).mpr
              (cs.single_mem_geometricRoots i))
        have hηβpos : 0 < η β := by simp only [β, map_neg]; linarith
        have hbase_neg : cs.dualRepresentation w (baseDualFunctional (B := B)) β < 0 := by
          simp only [β, cs.dualRepresentation_apply, map_neg, Representation.inv_self_apply]
          have hp := baseDualFunctional_apply_pos
            (cs.mem_posGeometricRoots.mp (cs.single_mem_posGeometricRoots i)).2
          linarith
        by_cases hβJ : β ∈ parabolicRoots cs (cs.parabolic J)
        · have hφ₀0 : φ₀ β = 0 := by
            have h := hβJ
            rw [← hφ₀stab, parabolicRoots_dualStabilizer] at h
            exact h.2
          have hψpos : 0 < ψ' β := by
            have hval : η β = ε * ψ' β := by simp [η, hφ₀0]
            rw [hval] at hηβpos
            exact pos_of_mul_pos_right hηβpos hεpos.le
          have hfix := congrFun hC.2 β
          rw [chamberProj_of_mem_ne cs hβJ hψpos.ne', hCw, signPattern_of_mem cs hβJ,
            rootSign_pos hψpos, rootSign_neg hbase_neg] at hfix
          omega
        · -- `β ∉ Φ_{W_J}`, so `w ∈ W_J` preserves sign of `β`: `w⁻¹ β` has same sign as `β`!
          have hpos_of_neg : ∀ γ ∈ cs.posGeometricRoots,
              γ ∉ parabolicRoots cs (cs.parabolic J) →
                cs.geometricRepresentation w⁻¹ γ ∈ cs.posGeometricRoots := by
            intro γ hγ hγnot
            have hw_inv : w⁻¹ ∈ cs.parabolic J := inv_mem hwJ
            obtain ⟨ω, hωJ, hprod⟩ := cs.exists_wordProd_eq_of_mem_parabolic hw_inv
            rw [← hprod]
            clear hprod hw_inv
            revert γ hγ hγnot
            induction ω with
            | nil => intro γ hγ _; simpa using hγ
            | cons j ω ih =>
              intro γ hγ hγnot
              rw [cs.wordProd_cons, map_mul, mul_apply_eq_comp,
                cs.geometricRepresentation_simple]
              have hωJ' : ∀ k ∈ ω, k ∈ J := fun k hk ↦ hωJ k (List.mem_cons_of_mem j hk)
              have hγ_step := ih hωJ' γ hγ hγnot
              have hω_mem : cs.wordProd ω ∈ cs.parabolic J := cs.wordProd_mem_parabolic hωJ'
              have hγ_step_not : cs.geometricRepresentation (cs.wordProd ω) γ ∉
                  parabolicRoots cs (cs.parabolic J) := by
                intro hmem'
                have hnorm : cs.wordProd ω ∈ Subgroup.normalizer (cs.parabolic J : Set W) :=
                  Subgroup.le_normalizer hω_mem
                exact hγnot ((geometricRepresentation_mem_parabolicRoots_of_normalizer cs
                  hnorm).mp hmem')
              have hjJ : j ∈ J := hωJ j List.mem_cons_self
              have hne : cs.geometricRepresentation (cs.wordProd ω) γ ≠ Finsupp.single j 1 := by
                intro heq
                apply hγ_step_not
                rw [heq, mem_parabolicRoots_parabolic_iff]
                exact ⟨cs.single_mem_geometricRoots j, CoxeterSystem.single_mem_rootSubspace hjJ⟩
              exact ((cs.bijOn_simple_posGeometricRoots_sdiff j).mapsTo ⟨hγ_step, hne⟩).1
          rcases cs.pos_or_neg_of_mem_geometricRoots hβroot with hβpos | hβneg
          · have hwβ := hpos_of_neg β (cs.mem_posGeometricRoots.mpr ⟨hβroot, hβpos⟩) hβJ
            have hbp : 0 < cs.dualRepresentation w (baseDualFunctional (B := B)) β := by
              rw [cs.dualRepresentation_apply]
              exact baseDualFunctional_apply_pos (cs.mem_posGeometricRoots.mp hwβ).2
            linarith
          · have hmβpos : -β ∈ cs.posGeometricRoots :=
              cs.neg_mem_posGeometricRoots_iff.mpr (cs.mem_negGeometricRoots.mpr ⟨hβroot, hβneg⟩)
            have hmβnot : -β ∉ parabolicRoots cs (cs.parabolic J) := by
              rwa [neg_mem_parabolicRoots_iff]
            have hηneg : 0 < η (-β) := hη_pos_out (-β) hmβpos hmβnot
            rw [map_neg] at hηneg
            linarith
      have hχw : χ ∈ cs.chamber (b⁻¹ * w) := by
        rw [cs.chamber_mul]
        exact ⟨η, hηw, rfl⟩
      have hbwK : b⁻¹ * w ∈ cs.parabolic (cs.wallStabilizerSet χ) :=
        (cs.mem_chamber_iff_mem_parabolic_wallStabilizerSet hχc).mp hχw
      have haη : a.val ∈ cs.dualStabilizer η := by
        rw [hη_eq_bχ, cs.dualStabilizer_dualRepresentation_eq_map_parabolic hχc b]
        refine ⟨b⁻¹ * w, hbwK, ?_⟩
        simp [w, mul_assoc]
      rw [hη_stab] at haη
      exact ⟨⟨a.val, haη⟩, ha⟩
    · rintro ⟨h, rfl⟩
      have hnorm : h.val ∈ Subgroup.normalizer (cs.parabolic J : Set W) :=
        Subgroup.le_normalizer h.property.2
      refine ⟨actSignPattern_mem_parabolicChambers cs hnorm hC₀_star.1, ?_⟩
      have hfix : cs.dualRepresentation h.val ψ' = ψ' := cs.mem_dualStabilizer_iff.mp h.property.1
      calc chamberProj cs (cs.parabolic J) ψ' (actSignPattern cs h.val C₀)
          = chamberProj cs (cs.parabolic J) (cs.dualRepresentation h.val ψ')
              (actSignPattern cs h.val C₀) := by rw [hfix]
        _ = actSignPattern cs h.val (chamberProj cs (cs.parabolic J) ψ' C₀) :=
              chamberProj_normalizer_equiv cs hnorm ψ' C₀
        _ = actSignPattern cs h.val C₀ := by rw [hC₀_star.2]
  -- Conjugate from `cs.parabolic J` to `R = u W_J u⁻¹`.
  rcases (isParabolic_iff cs).mp hR with ⟨u, J, rfl⟩
  let ψ' := cs.dualRepresentation u⁻¹ ψ
  obtain ⟨D₀, hD₀_star, hD₀_iff⟩ := hstd J ψ'
  have hmap_inv : Subgroup.map (MulAut.conj u⁻¹).toMonoidHom
      (Subgroup.map (MulAut.conj u).toMonoidHom (cs.parabolic J)) = cs.parabolic J := by
    ext x
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa [mul_assoc] using hy
    · intro hx; exact ⟨u * x * u⁻¹, ⟨x, hx, rfl⟩, by group⟩
  have hproj_conj : ∀ (g : W) (S : Subgroup W) (χ : Module.Dual ℝ (B →₀ ℝ)) (C : (B →₀ ℝ) → ℤ),
      chamberProj cs (Subgroup.map (MulAut.conj g).toMonoidHom S)
          (cs.dualRepresentation g χ) (actSignPattern cs g C) =
        actSignPattern cs g (chamberProj cs S χ C) := by
    intro g S χ C
    ext β
    have hiff : cs.geometricRepresentation g⁻¹ β ∈ parabolicRoots cs S ↔
        β ∈ parabolicRoots cs (Subgroup.map (MulAut.conj g).toMonoidHom S) := by
      have h := geometricRepresentation_mem_parabolicRoots_conj cs g S
        (β := cs.geometricRepresentation g⁻¹ β)
      simpa using h.symm
    rw [actSignPattern_apply]
    by_cases hβ : β ∈ parabolicRoots cs (Subgroup.map (MulAut.conj g).toMonoidHom S)
    · have hβ' : cs.geometricRepresentation g⁻¹ β ∈ parabolicRoots cs S := hiff.mpr hβ
      by_cases h0 : χ (cs.geometricRepresentation g⁻¹ β) = 0
      · have h0' : cs.dualRepresentation g χ β = 0 := by
          simpa [cs.dualRepresentation_apply] using h0
        rw [chamberProj_of_mem_eq cs hβ h0', chamberProj_of_mem_eq cs hβ' h0, actSignPattern_apply]
      · have h0' : cs.dualRepresentation g χ β ≠ 0 := by
          simpa [cs.dualRepresentation_apply] using h0
        rw [chamberProj_of_mem_ne cs hβ h0', chamberProj_of_mem_ne cs hβ' h0,
          cs.dualRepresentation_apply]
    · have hβ' : cs.geometricRepresentation g⁻¹ β ∉ parabolicRoots cs S := mt hiff.mp hβ
      rw [chamberProj_of_notMem cs hβ, chamberProj_of_notMem cs hβ']
  have hstar_conj : ∀ C, C ∈ starChambers cs (Subgroup.map (MulAut.conj u).toMonoidHom
      (cs.parabolic J)) ψ ↔ actSignPattern cs u⁻¹ C ∈ starChambers cs (cs.parabolic J) ψ' := by
    intro C
    constructor
    · rintro ⟨hCch, hCfix⟩
      refine ⟨hmap_inv ▸ actSignPattern_mem_parabolicChambers_conj cs hCch u⁻¹, ?_⟩
      have h1 := hproj_conj u⁻¹ (Subgroup.map (MulAut.conj u).toMonoidHom (cs.parabolic J)) ψ C
      rw [hmap_inv] at h1
      rw [h1, hCfix]
    · rintro ⟨hCch, hCfix⟩
      have hCu : C = actSignPattern cs u (actSignPattern cs u⁻¹ C) := by
        rw [← actSignPattern_mul, mul_inv_cancel, actSignPattern_one]
      refine ⟨hCu ▸ actSignPattern_mem_parabolicChambers_conj cs hCch u, ?_⟩
      have hψeq : ψ = cs.dualRepresentation u ψ' := by simp [ψ']
      conv_lhs => rw [hψeq, hCu]
      rw [hproj_conj u (cs.parabolic J) ψ' (actSignPattern cs u⁻¹ C), hCfix, ← hCu]
  refine ⟨actSignPattern cs u D₀, ?_, fun C ↦ ?_⟩
  · rw [hstar_conj, ← actSignPattern_mul, inv_mul_cancel, actSignPattern_one]
    exact hD₀_star
  · rw [hstar_conj, hD₀_iff]
    constructor
    · rintro ⟨h, hh⟩
      refine ⟨⟨u * h.val * u⁻¹, ?_, ⟨h.val, h.property.2, rfl⟩⟩, ?_⟩
      · change u * h.val * u⁻¹ ∈ cs.dualStabilizer ψ
        rw [cs.mem_dualStabilizer_iff]
        have hhfix : cs.dualRepresentation h.val (cs.dualRepresentation u⁻¹ ψ) =
            cs.dualRepresentation u⁻¹ ψ := cs.mem_dualStabilizer_iff.mp h.property.1
        calc cs.dualRepresentation (u * h.val * u⁻¹) ψ
            = cs.dualRepresentation u
                (cs.dualRepresentation h.val (cs.dualRepresentation u⁻¹ ψ)) := by
                rw [mul_assoc, dualRep_mul, dualRep_mul]
          _ = cs.dualRepresentation u (cs.dualRepresentation u⁻¹ ψ) := by rw [hhfix]
          _ = ψ := Representation.self_inv_apply cs.dualRepresentation u ψ
      · calc actSignPattern cs (u * h.val * u⁻¹) (actSignPattern cs u D₀)
            = actSignPattern cs u (actSignPattern cs h.val
                (actSignPattern cs u⁻¹ (actSignPattern cs u D₀))) := by
                rw [actSignPattern_mul, actSignPattern_mul]
          _ = actSignPattern cs u (actSignPattern cs h.val D₀) := by
                rw [← actSignPattern_mul cs u⁻¹, inv_mul_cancel, actSignPattern_one]
          _ = actSignPattern cs u (actSignPattern cs u⁻¹ C) := by rw [hh]
          _ = C := by rw [← actSignPattern_mul, mul_inv_cancel, actSignPattern_one]
    · rintro ⟨h, rfl⟩
      have hhJ : u⁻¹ * h.val * u ∈ cs.parabolic J := by
        rcases h.property.2 with ⟨x, hx, hxe⟩
        have hxe' : u * x * u⁻¹ = h.val := hxe
        have : u⁻¹ * h.val * u = x := by rw [← hxe']; group
        rwa [this]
      have hhψ' : u⁻¹ * h.val * u ∈ cs.dualStabilizer ψ' := by
        rw [cs.mem_dualStabilizer_iff]
        have hhfix : cs.dualRepresentation h.val ψ = ψ := cs.mem_dualStabilizer_iff.mp h.property.1
        calc cs.dualRepresentation (u⁻¹ * h.val * u) ψ'
            = cs.dualRepresentation u⁻¹
                (cs.dualRepresentation h.val (cs.dualRepresentation u ψ')) := by
                rw [mul_assoc, dualRep_mul, dualRep_mul]
          _ = cs.dualRepresentation u⁻¹ (cs.dualRepresentation h.val ψ) := by simp [ψ']
          _ = cs.dualRepresentation u⁻¹ ψ := by rw [hhfix]
          _ = ψ' := rfl
      refine ⟨⟨u⁻¹ * h.val * u, hhψ', hhJ⟩, ?_⟩
      calc actSignPattern cs (u⁻¹ * h.val * u) D₀
          = actSignPattern cs u⁻¹ (actSignPattern cs h.val (actSignPattern cs u D₀)) := by
              rw [actSignPattern_mul, actSignPattern_mul]

/-- Characterization of `fixedProjChambers cs R φ r`: empty if `H(Q₀, r) ⊓ P(r) ≠ ⊥`, and
otherwise a single simply transitive orbit of `C_{Q₀}(r)` (where `Q₀ = cs.dualStabilizer φ ⊓ R`). -/
theorem fixedProjChambers_structure [Finite W] {R : Subgroup W} (hR : IsParabolic cs R)
    (φ : Module.Dual ℝ (B →₀ ℝ)) {r : W} (hr : r ∈ Subgroup.normalizer (R : Set W)) :
    let Q₀ := cs.dualStabilizer φ ⊓ R
    (parabolicCore Q₀ r ⊓ parabolicClosure cs {r} ≠ ⊥ → fixedProjChambers cs R φ r = ∅) ∧
    (parabolicCore Q₀ r ⊓ parabolicClosure cs {r} = ⊥ →
      (fixedProjChambers cs R φ r).Nonempty ∧
      ∀ C₁ ∈ fixedProjChambers cs R φ r, ∀ C₂ ∈ fixedProjChambers cs R φ r,
        ∃! a : {a : Q₀ // a.val * r = r * a.val}, actSignPattern cs a.val.val C₁ = C₂) := by
  intro Q₀
  let H := parabolicCore Q₀ r
  obtain ⟨ψ, hψ_stab, hψ_zero, hfix_eq⟩ :=
    exists_core_functional_eq_fixedProjChambers cs hR φ hr
  have hH_par : IsParabolic cs H :=
    isParabolic_parabolicCore cs
      (isParabolic_inf cs ((isParabolic_iff_exists_dualStabilizer cs).mpr ⟨φ, rfl⟩) hR) r
  have hPr_par : IsParabolic cs (parabolicClosure cs {r}) := isParabolic_parabolicClosure cs {r}
  have hHr_norm : r ∈ Subgroup.normalizer (H : Set W) := mem_normalizer_parabolicCore Q₀ r
  have hfix_char : ∀ C, C ∈ fixedProjChambers cs R ψ r ↔
      C ∈ starChambers cs R ψ ∧
        ∀ β ∈ parabolicRoots cs H, C (cs.geometricRepresentation r⁻¹ β) = C β := by
    intro C
    constructor
    · rintro ⟨hCch, hCfix⟩
      have hCstar : C ∈ starChambers cs R ψ := ⟨hCch, by
        calc chamberProj cs R ψ C
            = chamberProj cs R ψ (chamberProj cs R ψ (actSignPattern cs r C)) := by rw [hCfix]
          _ = chamberProj cs R ψ (actSignPattern cs r C) := chamberProj_idem cs R ψ _
          _ = C := hCfix⟩
      refine ⟨hCstar, fun β hβH ↦ ?_⟩
      have hβR : β ∈ parabolicRoots cs R :=
        parabolicRoots_mono cs ((parabolicCore_le Q₀ r).trans inf_le_right) hβH
      have hψ0 : ψ β = 0 := (hψ_zero β hβR).mpr hβH
      have hev := congrFun hCfix β
      rwa [chamberProj_of_mem_eq cs hβR hψ0, actSignPattern_apply] at hev
    · rintro ⟨hCstar, hCinv⟩
      refine ⟨hCstar.1, ?_⟩
      ext β
      by_cases hβR : β ∈ parabolicRoots cs R
      · by_cases hψ0 : ψ β = 0
        · rw [chamberProj_of_mem_eq cs hβR hψ0, actSignPattern_apply]
          exact hCinv β ((hψ_zero β hβR).mp hψ0)
        · have hev := congrFun hCstar.2 β
          rw [chamberProj_of_mem_ne cs hβR hψ0] at hev ⊢
          exact hev
      · have hev := congrFun hCstar.2 β
        rw [chamberProj_of_notMem cs hβR] at hev ⊢
        exact hev
  constructor
  · intro hne
    rw [hfix_eq]
    refine Set.eq_empty_iff_forall_notMem.mpr fun C hC ↦ hne ?_
    obtain ⟨hCstar, hCinv⟩ := (hfix_char C).mp hC
    rcases (mem_parabolicChambers_iff cs).mp hCstar.1 with ⟨w, rfl⟩
    rw [← parabolicRoots_eq_empty_iff cs (isParabolic_inf cs hH_par hPr_par),
      parabolicRoots_inf cs hH_par hPr_par]
    refine Set.eq_empty_iff_forall_notMem.mpr fun β ⟨hβH, hβPr⟩ ↦ ?_
    let m := orderOf r
    have hmpos : 0 < m := orderOf_pos r
    let vbar : Module.Dual ℝ (B →₀ ℝ) :=
      ∑ k ∈ Finset.range m, cs.dualRepresentation (r ^ k)
        (cs.dualRepresentation w (baseDualFunctional (B := B)))
    have hvbar_fix : cs.dualRepresentation r vbar = vbar := by
      dsimp only [vbar]
      rw [map_sum]
      have hshift : ∑ k ∈ Finset.range m,
          cs.dualRepresentation r (cs.dualRepresentation (r ^ k)
            (cs.dualRepresentation w (baseDualFunctional (B := B)))) =
          ∑ k ∈ Finset.range m,
            cs.dualRepresentation (r ^ (k + 1))
              (cs.dualRepresentation w (baseDualFunctional (B := B))) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← dualRep_mul, pow_succ']
      obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hmpos.ne'
      rw [hshift, hm', Finset.sum_range_succ, Finset.sum_range_succ',
        show m' + 1 = m by omega, pow_orderOf_eq_one, pow_zero, map_one]
    have hvbar_zero : vbar β = 0 := by
      have hle : parabolicClosure cs {r} ≤ cs.dualStabilizer vbar :=
        (parabolicClosure_le_iff cs
          ((isParabolic_iff_exists_dualStabilizer cs).mpr ⟨vbar, rfl⟩)).mpr
          (by simpa [cs.mem_dualStabilizer_iff] using hvbar_fix)
      exact ((mem_parabolicRoots_iff cs).mp hβPr).2 vbar hle
    -- Yet every summand of `vbar β` has the same nonzero sign!
    have hβR : β ∈ parabolicRoots cs R :=
      parabolicRoots_mono cs ((parabolicCore_le Q₀ r).trans inf_le_right) hβH
    have hterm_sign : ∀ k : ℕ,
        rootSign (cs.dualRepresentation (r ^ k)
          (cs.dualRepresentation w (baseDualFunctional (B := B))) β) =
        rootSign (cs.dualRepresentation w (baseDualFunctional (B := B)) β) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hβkH : cs.geometricRepresentation (r ^ k)⁻¹ β ∈ parabolicRoots cs H :=
          (geometricRepresentation_mem_parabolicRoots_of_normalizer cs
            (inv_mem (pow_mem hHr_norm k))).mpr hβH
        have hβkR : cs.geometricRepresentation (r ^ k)⁻¹ β ∈ parabolicRoots cs R :=
          parabolicRoots_mono cs ((parabolicCore_le Q₀ r).trans inf_le_right) hβkH
        have hβk1R : cs.geometricRepresentation (r ^ (k + 1))⁻¹ β ∈ parabolicRoots cs R := by
          have : cs.geometricRepresentation (r ^ (k + 1))⁻¹ β =
              cs.geometricRepresentation r⁻¹ (cs.geometricRepresentation (r ^ k)⁻¹ β) := by
            rw [pow_succ, mul_inv_rev, map_mul, mul_apply_eq_comp]
          rw [this]
          exact (geometricRepresentation_mem_parabolicRoots_of_normalizer cs
            (inv_mem hr)).mpr hβkR
        have hstep := hCinv (cs.geometricRepresentation (r ^ k)⁻¹ β) hβkH
        rw [show cs.geometricRepresentation r⁻¹ (cs.geometricRepresentation (r ^ k)⁻¹ β) =
            cs.geometricRepresentation (r ^ (k + 1))⁻¹ β by
              rw [pow_succ, mul_inv_rev, map_mul, mul_apply_eq_comp]] at hstep
        rw [signPattern_of_mem cs hβk1R, signPattern_of_mem cs hβkR] at hstep
        rw [← ih]
        calc rootSign (cs.dualRepresentation (r ^ (k + 1))
              (cs.dualRepresentation w (baseDualFunctional (B := B))) β)
            = rootSign (cs.dualRepresentation w (baseDualFunctional (B := B))
                (cs.geometricRepresentation (r ^ (k + 1))⁻¹ β)) := by
                rw [cs.dualRepresentation_apply]
          _ = rootSign (cs.dualRepresentation w (baseDualFunctional (B := B))
                (cs.geometricRepresentation (r ^ k)⁻¹ β)) := hstep
          _ = rootSign (cs.dualRepresentation (r ^ k)
                (cs.dualRepresentation w (baseDualFunctional (B := B))) β) := by
                conv_rhs => rw [cs.dualRepresentation_apply]
    have hne0 : cs.dualRepresentation w (baseDualFunctional (B := B)) β ≠ 0 := by
      rw [cs.dualRepresentation_apply]
      have hγ := (cs.geometricRepresentation_apply_mem_geometricRoots_iff w⁻¹).mpr
        ((mem_parabolicRoots_iff cs).mp hβH).1
      rcases cs.pos_or_neg_of_mem_geometricRoots hγ with hp | hn
      · exact (baseDualFunctional_apply_pos hp).ne'
      · have hp := baseDualFunctional_apply_pos (neg_pos.mpr hn)
        rw [map_neg] at hp; linarith
    have hvbar_eval : vbar β = ∑ k ∈ Finset.range m,
        cs.dualRepresentation (r ^ k)
          (cs.dualRepresentation w (baseDualFunctional (B := B))) β := by
      simp [vbar]
    rcases lt_or_gt_of_ne hne0 with hneg | hpos
    · have hsum_pos : 0 < -vbar β := by
        rw [hvbar_eval, ← Finset.sum_neg_distrib]
        refine Finset.sum_pos (fun k _ ↦ ?_) ⟨0, Finset.mem_range.mpr hmpos⟩
        have hs := hterm_sign k
        rw [rootSign_neg hneg] at hs
        have hlt : cs.dualRepresentation (r ^ k)
            (cs.dualRepresentation w (baseDualFunctional (B := B))) β < 0 := by
          by_contra hge
          push Not at hge
          rcases lt_or_eq_of_le hge with h1 | h0
          · rw [rootSign_pos h1] at hs; omega
          · rw [← h0, rootSign_zero] at hs; omega
        linarith
      linarith
    · have hsum_pos : 0 < vbar β := by
        rw [hvbar_eval]
        refine Finset.sum_pos (fun k _ ↦ ?_) ⟨0, Finset.mem_range.mpr hmpos⟩
        have hs := hterm_sign k
        rw [rootSign_pos hpos] at hs
        by_contra hle
        push Not at hle
        rcases lt_or_eq_of_le hle with h1 | h0
        · rw [rootSign_neg h1] at hs; omega
        · rw [h0, rootSign_zero] at hs; omega
      linarith
  · intro hbot
    rw [hfix_eq]
    have hdisj : parabolicRoots cs H ∩ parabolicRoots cs (parabolicClosure cs {r}) = ∅ := by
      rw [← parabolicRoots_inf cs hH_par hPr_par, hbot, parabolicRoots_bot]
    -- Build an element of `fixedProjChambers cs R ψ r`.
    have hnonempty : (fixedProjChambers cs R ψ r).Nonempty := by
      classical
      let E : Submodule ℝ (Module.Dual ℝ (B →₀ ℝ)) :=
        { carrier := {χ | cs.dualRepresentation r χ = χ}
          add_mem' := fun {x y} hx hy ↦ by
            change cs.dualRepresentation r (x + y) = x + y
            rw [map_add, hx, hy]
          zero_mem' := by change cs.dualRepresentation r 0 = 0; simp
          smul_mem' := fun c {x} hx ↦ by
            change cs.dualRepresentation r (c • x) = c • x
            rw [map_smul, hx] }
      let kerSub (β : B →₀ ℝ) : Submodule ℝ E :=
        { carrier := {χ : E | χ.val β = 0}
          add_mem' := fun {x y} hx hy ↦ by change x.val β + y.val β = 0; rw [hx, hy, add_zero]
          zero_mem' := by change (0 : Module.Dual ℝ (B →₀ ℝ)) β = 0; simp
          smul_mem' := fun c {x} hx ↦ by change c * x.val β = 0; rw [hx, mul_zero] }
      have hHfin : (parabolicRoots cs H).Finite :=
        (finite_geometricRoots cs).subset fun _ h ↦ ((mem_parabolicRoots_iff cs).mp h).1
      have hproper : ∀ β ∈ hHfin.toFinset, kerSub β ≠ ⊤ := by
        intro β hβ htop
        have hβH : β ∈ parabolicRoots cs H := hHfin.mem_toFinset.mp hβ
        have hβPr : β ∈ parabolicRoots cs (parabolicClosure cs {r}) := by
          rw [mem_parabolicRoots_iff]
          refine ⟨((mem_parabolicRoots_iff cs).mp hβH).1, fun χ hχ ↦ ?_⟩
          have hrχ : cs.dualRepresentation r χ = χ :=
            cs.mem_dualStabilizer_iff.mp (hχ (subset_parabolicClosure cs {r} rfl))
          have hmem : (⟨χ, hrχ⟩ : E) ∈ kerSub β := htop ▸ Submodule.mem_top
          exact hmem
        have : β ∈ parabolicRoots cs H ∩ parabolicRoots cs (parabolicClosure cs {r}) :=
          ⟨hβH, hβPr⟩
        rw [hdisj] at this
        exact this
      obtain ⟨x, hx⟩ := exists_notMem_finset_submodules (hHfin.toFinset.image kerSub) (by
        intro S hS
        rcases Finset.mem_image.mp hS with ⟨β, hβ, rfl⟩
        exact hproper β hβ)
      have hxne : ∀ β ∈ parabolicRoots cs H, x.val β ≠ 0 := fun β hβ h0 ↦
        hx (kerSub β) (Finset.mem_image_of_mem kerSub (hHfin.mem_toFinset.mpr hβ)) h0
      obtain ⟨ε, -, hε⟩ :=
        exists_small_pos_perturbation cs x.val (baseDualFunctional (B := B))
      have hχne : ∀ β ∈ cs.geometricRoots,
          (x.val + ε • baseDualFunctional (B := B)) β ≠ 0 := by
        intro β hβ
        have hs := hε β hβ
        intro h0
        rw [h0, rootSign_zero] at hs
        split_ifs at hs with hx0
        · exact hx0 (rootSign_eq_zero_iff.mp hs.symm)
        · have hbne : baseDualFunctional β ≠ 0 := by
            rcases cs.pos_or_neg_of_mem_geometricRoots hβ with hp | hn
            · exact (baseDualFunctional_apply_pos hp).ne'
            · have hp := baseDualFunctional_apply_pos (neg_pos.mpr hn)
              rw [map_neg] at hp; linarith
          exact hbne (rootSign_eq_zero_iff.mp hs.symm)
      obtain ⟨z, hz⟩ := signPattern_eq_parabolicChamber_of_ne_zero cs R hχne
      let Cz := signPattern cs R (cs.dualRepresentation z (baseDualFunctional (B := B)))
      let C := chamberProj cs R ψ Cz
      refine ⟨C, (hfix_char C).mpr ⟨⟨chamberProj_mem_parabolicChambers cs R ψ
        (signPattern_dualRepresentation_mem_parabolicChambers cs R z),
        chamberProj_idem cs R ψ Cz⟩, fun β hβH ↦ ?_⟩⟩
      have hβR : β ∈ parabolicRoots cs R :=
        parabolicRoots_mono cs ((parabolicCore_le Q₀ r).trans inf_le_right) hβH
      have hβ'H : cs.geometricRepresentation r⁻¹ β ∈ parabolicRoots cs H :=
        (geometricRepresentation_mem_parabolicRoots_of_normalizer cs (inv_mem hHr_norm)).mpr hβH
      have hβ'R : cs.geometricRepresentation r⁻¹ β ∈ parabolicRoots cs R :=
        parabolicRoots_mono cs ((parabolicCore_le Q₀ r).trans inf_le_right) hβ'H
      have hψ0 : ψ β = 0 := (hψ_zero β hβR).mpr hβH
      have hψ0' : ψ (cs.geometricRepresentation r⁻¹ β) = 0 := (hψ_zero _ hβ'R).mpr hβ'H
      dsimp only [C]
      rw [chamberProj_of_mem_eq cs hβ'R hψ0', chamberProj_of_mem_eq cs hβR hψ0]
      change Cz (cs.geometricRepresentation r⁻¹ β) = Cz β
      dsimp only [Cz]
      have hne1 : x.val (cs.geometricRepresentation r⁻¹ β) ≠ 0 := hxne _ hβ'H
      have hne2 : x.val β ≠ 0 := hxne _ hβH
      rw [← hz, signPattern_of_mem cs hβ'R, signPattern_of_mem cs hβR,
        hε _ ((mem_parabolicRoots_iff cs).mp hβ'H).1,
        hε _ ((mem_parabolicRoots_iff cs).mp hβH).1]
      split_ifs
      have hxinv : x.val (cs.geometricRepresentation r⁻¹ β) = x.val β := by
        rw [← cs.dualRepresentation_apply, x.property]
      rw [hxinv]
    refine ⟨hnonempty, fun C₁ hC₁ C₂ hC₂ ↦ ?_⟩
    obtain ⟨hC₁star, hC₁inv⟩ := (hfix_char C₁).mp hC₁
    obtain ⟨hC₂star, hC₂inv⟩ := (hfix_char C₂).mp hC₂
    obtain ⟨C₀, _, hstar_iff⟩ := starChambers_eq_orbit cs hR ψ
    obtain ⟨h₁, hh₁⟩ := (hstar_iff C₁).mp hC₁star
    obtain ⟨h₂, hh₂⟩ := (hstar_iff C₂).mp hC₂star
    let h := h₂ * h₁⁻¹
    have hhH : h.val ∈ H := (SetLike.ext_iff.mp hψ_stab h.val).mp h.property
    have hhQ₀ : h.val ∈ Q₀ := parabolicCore_le Q₀ r hhH
    have hh_act : actSignPattern cs h.val C₁ = C₂ := by
      rw [← hh₁, ← hh₂]
      dsimp only [h]
      rw [Subgroup.coe_mul, Subgroup.coe_inv, actSignPattern_mul, ← actSignPattern_mul cs h₁.val⁻¹,
        inv_mul_cancel, actSignPattern_one]
    -- Show `r * h.1 * r⁻¹ = h.1` by comparing `actSignPattern cs (r * h.1 * r⁻¹) C₁` with `C₂`.
    have hrh_act : actSignPattern cs (r * h.val * r⁻¹) C₁ = C₂ := by
      have hrh_mem : r * h.val * r⁻¹ ∈ H := parabolicCore_conj_mem hhH
      have hrh_stab : r * h.val * r⁻¹ ∈ cs.dualStabilizer ψ ⊓ R :=
        (SetLike.ext_iff.mp hψ_stab _).mpr hrh_mem
      have hrh_star : actSignPattern cs (r * h.val * r⁻¹) C₁ ∈ starChambers cs R ψ := by
        rw [← hh₁, ← actSignPattern_mul]
        exact (hstar_iff _).mpr ⟨⟨r * h.val * r⁻¹, hrh_stab⟩ * h₁, rfl⟩
      ext β
      by_cases hβR : β ∈ parabolicRoots cs R
      · by_cases hψ0 : ψ β = 0
        · have hβH : β ∈ parabolicRoots cs H := (hψ_zero β hβR).mp hψ0
          have hβ'H : cs.geometricRepresentation r⁻¹ β ∈ parabolicRoots cs H :=
            (geometricRepresentation_mem_parabolicRoots_of_normalizer cs
              (inv_mem hHr_norm)).mpr hβH
          have hβ''H : cs.geometricRepresentation h.val⁻¹ (cs.geometricRepresentation r⁻¹ β) ∈
              parabolicRoots cs H :=
            (geometricRepresentation_mem_parabolicRoots_of_normalizer cs
              (Subgroup.le_normalizer (inv_mem hhH))).mpr hβ'H
          calc actSignPattern cs (r * h.val * r⁻¹) C₁ β
              = C₁ (cs.geometricRepresentation r
                  (cs.geometricRepresentation h.val⁻¹
                    (cs.geometricRepresentation r⁻¹ β))) := by
                  simp [actSignPattern_apply, mul_inv_rev, map_mul, mul_assoc]
            _ = C₁ (cs.geometricRepresentation h.val⁻¹
                  (cs.geometricRepresentation r⁻¹ β)) := by
                  have h1 := hC₁inv
                    (cs.geometricRepresentation r
                      (cs.geometricRepresentation h.val⁻¹ (cs.geometricRepresentation r⁻¹ β)))
                    ((geometricRepresentation_mem_parabolicRoots_of_normalizer cs hHr_norm).mpr
                      hβ''H)
                  simpa using h1.symm
            _ = actSignPattern cs h.val C₁ (cs.geometricRepresentation r⁻¹ β) := by
                  rw [actSignPattern_apply]
            _ = C₂ (cs.geometricRepresentation r⁻¹ β) := by rw [hh_act]
            _ = C₂ β := hC₂inv β hβH
        · have hev1 := congrFun hrh_star.2 β
          have hev2 := congrFun hC₂star.2 β
          rw [chamberProj_of_mem_ne cs hβR hψ0] at hev1 hev2
          exact hev1.symm.trans hev2
      · have hev1 := congrFun hrh_star.2 β
        have hev2 := congrFun hC₂star.2 β
        rw [chamberProj_of_notMem cs hβR] at hev1 hev2
        exact hev1.symm.trans hev2
    obtain ⟨_, _, huniq⟩ := parabolicChambers_simply_transitive cs hR hC₁.1 hC₂.1
    have hrh_eq : r * h.val * r⁻¹ = h.val := by
      have heq1 := huniq ⟨r * h.val * r⁻¹, (parabolicCore_le Q₀ r (parabolicCore_conj_mem hhH)).2⟩
        hrh_act
      have heq2 := huniq ⟨h.val, hhQ₀.2⟩ hh_act
      exact congrArg Subtype.val (heq1.trans heq2.symm)
    have hcomm : h.val * r = r * h.val := by
      calc h.val * r = (r * h.val * r⁻¹) * r := by rw [hrh_eq]
        _ = r * h.val := by group
    refine ⟨⟨⟨h.val, hhQ₀⟩, hcomm⟩, hh_act, fun a ha ↦ ?_⟩
    have heq1 := huniq ⟨a.val.val, a.val.property.2⟩ ha
    have heq2 := huniq ⟨h.val, hhQ₀.2⟩ hh_act
    have hval : a.val.val = h.val := congrArg Subtype.val (heq1.trans heq2.symm)
    exact Subtype.ext (Subtype.ext hval)

/-- Cardinality of `fixedProjChambers cs R φ r` equals `parabolicFixedCount cs (stab φ ⊓ R) r`. -/
theorem card_fixedProjChambers [Finite W] {R : Subgroup W} (hR : IsParabolic cs R)
    (φ : Module.Dual ℝ (B →₀ ℝ)) {r : W} (hr : r ∈ Subgroup.normalizer (R : Set W)) :
    Nat.card (fixedProjChambers cs R φ r) =
      parabolicFixedCount cs (cs.dualStabilizer φ ⊓ R) r := by
  classical
  let Q₀ := cs.dualStabilizer φ ⊓ R
  obtain ⟨hempty, hnonempty⟩ := fixedProjChambers_structure cs hR φ hr
  simp only [parabolicFixedCount]
  split_ifs with hbot
  · obtain ⟨⟨C₀, hC₀⟩, hst⟩ := hnonempty hbot
    refine Nat.card_congr ?_
    let e : {a : Q₀ // a.val * r = r * a.val} ≃ fixedProjChambers cs R φ r :=
      Equiv.ofBijective (fun a ↦ ⟨actSignPattern cs a.val.val C₀, by
        have ha_norm : a.val.val ∈ Subgroup.normalizer (R : Set W) :=
          Subgroup.le_normalizer a.val.property.2
        refine ⟨actSignPattern_mem_parabolicChambers cs ha_norm hC₀.1, ?_⟩
        have hafix : cs.dualRepresentation a.val.val φ = φ :=
          cs.mem_dualStabilizer_iff.mp a.val.property.1
        calc chamberProj cs R φ (actSignPattern cs r (actSignPattern cs a.val.val C₀))
            = chamberProj cs R φ (actSignPattern cs (r * a.val.val) C₀) := by
                rw [actSignPattern_mul]
          _ = chamberProj cs R φ (actSignPattern cs (a.val.val * r) C₀) := by rw [a.property]
          _ = chamberProj cs R (cs.dualRepresentation a.val.val φ)
                (actSignPattern cs a.val.val (actSignPattern cs r C₀)) := by
                rw [hafix, actSignPattern_mul]
          _ = actSignPattern cs a.val.val (chamberProj cs R φ (actSignPattern cs r C₀)) :=
                chamberProj_normalizer_equiv cs ha_norm φ _
          _ = actSignPattern cs a.val.val C₀ := by rw [hC₀.2]⟩)
        ⟨fun a₁ a₂ heq ↦ by
          have h1 := congrArg Subtype.val heq
          obtain ⟨_, _, huniq⟩ := hst C₀ hC₀ _ (by
            have := (a₁.val.property.2)
            exact ⟨actSignPattern_mem_parabolicChambers cs (Subgroup.le_normalizer this) hC₀.1, by
              have hafix : cs.dualRepresentation a₁.val.val φ = φ :=
                cs.mem_dualStabilizer_iff.mp a₁.val.property.1
              calc chamberProj cs R φ (actSignPattern cs r (actSignPattern cs a₁.val.val C₀))
                  = chamberProj cs R φ (actSignPattern cs (r * a₁.val.val) C₀) := by
                      rw [actSignPattern_mul]
                _ = chamberProj cs R φ (actSignPattern cs (a₁.val.val * r) C₀) := by
                    rw [a₁.property]
                _ = chamberProj cs R (cs.dualRepresentation a₁.val.val φ)
                      (actSignPattern cs a₁.val.val (actSignPattern cs r C₀)) := by
                      rw [hafix, actSignPattern_mul]
                _ = actSignPattern cs a₁.val.val (chamberProj cs R φ (actSignPattern cs r C₀)) :=
                      chamberProj_normalizer_equiv cs (Subgroup.le_normalizer this) φ _
                _ = actSignPattern cs a₁.val.val C₀ := by rw [hC₀.2]⟩)
          exact (huniq a₁ rfl).trans (huniq a₂ h1.symm).symm,
        fun ⟨C, hC⟩ ↦ by
          obtain ⟨a, ha, -⟩ := hst C₀ hC₀ C hC
          exact ⟨a, Subtype.ext ha⟩⟩
    exact e.symm
  · rw [hempty hbot]
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

/-- Special case `φ = 0`: for `q ∈ N_W(R)`, the number of `R`-chambers fixed by `q` equals
`parabolicFixedCount cs R q`. -/
theorem card_fixedChambers_eq_parabolicFixedCount [Finite W] {R : Subgroup W}
    (hR : IsParabolic cs R) {q : W} (hq : q ∈ Subgroup.normalizer (R : Set W)) :
    Nat.card {C : parabolicChambers cs R // actSignPattern cs q C.val = C.val} =
      parabolicFixedCount cs R q := by
  have h0 := card_fixedProjChambers cs hR 0 hq
  rw [cs.dualStabilizer_zero, top_inf_eq] at h0
  rw [← h0]
  refine Nat.card_congr ?_
  exact
    { toFun := fun ⟨⟨C, hC⟩, hfix⟩ ↦
        ⟨C, hC, by rw [chamberProj_zero_of_mem cs (actSignPattern_mem_parabolicChambers cs hq hC),
          hfix]⟩
      invFun := fun ⟨C, hC, hfix⟩ ↦
        ⟨⟨C, hC⟩, by
          rwa [chamberProj_zero_of_mem cs (actSignPattern_mem_parabolicChambers cs hq hC)] at hfix⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }


end FixedChamberCounts

end PaperLib.Coxeter
