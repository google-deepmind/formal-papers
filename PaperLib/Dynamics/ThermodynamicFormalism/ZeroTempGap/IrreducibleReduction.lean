module

public import PaperLib.Dynamics.ThermodynamicFormalism.ZeroTempGap.PrimitiveGap

import PaperLib.Dynamics.HyperbolicMarkovCoding.RuelleOperator
import TauCeti.Data.Matrix.Mul
import TauCeti.Dynamics.BirkhoffSum.Basic
import TauCeti.NumberTheory.FrobeniusNumber

/-!
# Irreducible-to-Primitive Cyclic Block Reduction for Zero-Temperature Pressure

Frobenius cyclic-class decomposition reducing any irreducible (possibly periodic) one-sided shift
of finite type to a primitive block shift, proving the zero-temperature pressure dichotomy for all
irreducible SFTs.

## Main declarations
- `Dynamics.HasZeroTempDichotomy`: zero-temperature affine-or-exponential-gap dichotomy predicate.
- `Dynamics.HasZeroTempDichotomy.scale`, `Dynamics.HasZeroTempDichotomy.sup`: algebraic closure
  properties of `Dynamics.HasZeroTempDichotomy`.
- `Dynamics.sftTopologicalPressure_dichotomy_of_isIrreducible`: zero-temperature pressure dichotomy
  for arbitrary irreducible finite-alphabet SFTs via cyclic-class block reduction.

## References

* Liangang Ma, Mark Pollicott, *Rigidity of pressures of H\"older potentials and the fitting of
  analytic functions via them*, arXiv:2210.16794 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset Set Topology
open scoped Matrix

namespace Dynamics

section Helpers

private lemma abs_smul_le {α : Type*} {f : α → ℝ} {M : ℝ} (hM : ∀ y, |f y| ≤ M) (c : ℝ) (y : α) :
    |(c • f) y| ≤ |c| * M := by
  simpa [abs_mul] using mul_le_mul_of_nonneg_left (hM y) (abs_nonneg c)

private def finBlockEquiv {A : Type*} (k m : ℕ) (hm : 0 < m) :
    (Fin k → Fin m → A) ≃ (Fin (k * m) → A) where
  toFun f i := f ⟨i.val / m, Nat.div_lt_of_lt_mul
      (by linarith [i.isLt])⟩ ⟨i.val % m, Nat.mod_lt _ hm⟩
  invFun w j r := w ⟨j.val * m + r.val, by have := j.isLt; have := r.isLt; nlinarith⟩
  left_inv f := by
    funext j r; dsimp; congr 1
    · exact Fin.ext (by dsimp; rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt r.isLt, add_zero])
    · exact Fin.ext (by dsimp; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt])
  right_inv w := funext fun i ↦ congrArg w (Fin.ext (Nat.div_add_mod' i.val m))

end Helpers

section IrreducibleReduction

/-- Zero-temperature affine-or-exponential-gap pressure dichotomy predicate for `F : ℝ → ℝ`. -/
def HasZeroTempDichotomy (F : ℝ → ℝ) : Prop :=
  ∃ β h₀ : ℝ, (∀ t : ℝ, 0 ≤ t → t * β + h₀ ≤ F t) ∧
    Tendsto (fun t : ℝ ↦ F t - t * β) atTop (𝓝 h₀) ∧
    ((∀ᶠ t in atTop, F t = t * β + h₀) ∨
      ∃ c > 0, ∃ α > 0, ∀ᶠ t in atTop, c * Real.exp (-α * t) ≤ F t - (t * β + h₀))

/-- Scaling invariance of `HasZeroTempDichotomy` by a positive factor `1 / d`. -/
lemma HasZeroTempDichotomy.scale {F G : ℝ → ℝ} {d : ℝ} (hd : 0 < d)
    (heq : ∀ t : ℝ, F t = (1 / d) * G t) (hG : HasZeroTempDichotomy G) :
    HasZeroTempDichotomy F := by
  obtain ⟨β, h₀, hlo, hlim, hdich⟩ := hG
  refine ⟨β / d, h₀ / d, fun t ht ↦ ?_, ?_, ?_⟩
  · rw [heq t]; have := mul_le_mul_of_nonneg_left (hlo t ht) (by positivity : 0 ≤ 1 / d)
    linarith [show (1 / d) * (t * β + h₀) = t * (β / d) + h₀ / d by ring]
  · have hrew : (fun t ↦ F t - t * (β / d)) = fun t ↦ (1 / d) * (G t - t * β) :=
      funext fun t ↦ by rw [heq t]; ring
    rw [hrew, show h₀ / d = (1 / d) * h₀ by ring]
    exact hlim.const_mul (1 / d)
  · rcases hdich with haff | ⟨c, hc, α, hα, hgap⟩
    · left; exact haff.mono fun t ht ↦ by rw [heq t, ht]; ring
    · right; refine ⟨c / d, div_pos hc hd, α, hα, hgap.mono fun t ht ↦ ?_⟩
      rw [heq t]
      have := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 1 / d)
      linarith [show (1 / d) * (c * Real.exp (-α * t)) = c / d * Real.exp (-α * t) by ring,
        show (1 / d) * (G t - (t * β + h₀)) = (1 / d) * G t - (t * (β / d) + h₀ / d) by ring]

private lemma HasZeroTempDichotomy.max_of_ev_le {F₁ F₂ : ℝ → ℝ}
    (h2 : HasZeroTempDichotomy F₂) (hle : ∀ᶠ t in atTop, F₁ t ≤ F₂ t) :
    HasZeroTempDichotomy (fun t ↦ max (F₁ t) (F₂ t)) := by
  obtain ⟨β, h₀, hlo, hlim, hdich⟩ := h2
  have hev : ∀ᶠ t in atTop, max (F₁ t) (F₂ t) = F₂ t := hle.mono fun t ht ↦ max_eq_right ht
  refine ⟨β, h₀, fun t ht ↦ (hlo t ht).trans (le_max_right _ _),
    hlim.congr' (hev.mono fun t ht ↦ by simp [ht]), ?_⟩
  rcases hdich with haff | ⟨c, hc, α, hα, hgap⟩
  · left; exact (hev.and haff).mono fun t ⟨h1, h2⟩ ↦ h1.trans h2
  · right; exact ⟨c, hc, α, hα, (hev.and hgap).mono fun t ⟨h1, h2⟩ ↦ by simpa [h1] using h2⟩

/-- Pointwise maximum of two functions satisfying `HasZeroTempDichotomy` satisfies it. -/
lemma HasZeroTempDichotomy.sup {F₁ F₂ : ℝ → ℝ}
    (h1 : HasZeroTempDichotomy F₁) (h2 : HasZeroTempDichotomy F₂) :
    HasZeroTempDichotomy (fun t ↦ max (F₁ t) (F₂ t)) := by
  have hev_lt : ∀ {G₁ G₂ : ℝ → ℝ} {β₁ β₂ h₁ h₂ : ℝ},
      Tendsto (fun t ↦ G₁ t - t * β₁) atTop (𝓝 h₁) →
      Tendsto (fun t ↦ G₂ t - t * β₂) atTop (𝓝 h₂) →
      β₁ < β₂ → ∀ᶠ t in atTop, G₁ t ≤ G₂ t := fun {G₁ G₂ β₁ β₂ h₁ h₂} hl1 hl2 hlt ↦ by
    have h1b := hl1.eventually (gt_mem_nhds (by linarith : h₁ < h₁ + 1))
    have h2b := hl2.eventually (lt_mem_nhds (by linarith : h₂ - 1 < h₂))
    have ht0 : ∀ᶠ t : ℝ in atTop, (h₁ - h₂ + 2) / (β₂ - β₁) ≤ t := eventually_ge_atTop _
    exact (h1b.and (h2b.and ht0)).mono fun t ⟨ha, hb, hc⟩ ↦ by
      have hpos : 0 < β₂ - β₁ := sub_pos.mpr hlt
      have hmul : h₁ - h₂ + 2 ≤ t * (β₂ - β₁) := by
        have := (div_le_iff₀ hpos).mp hc; linarith
      linarith
  obtain ⟨β₁, h₁, hlo1, hlim1, hd1⟩ := h1
  obtain ⟨β₂, h₂, hlo2, hlim2, hd2⟩ := h2
  rcases lt_trichotomy β₁ β₂ with hlt | rfl | hgt
  · exact HasZeroTempDichotomy.max_of_ev_le ⟨β₂, h₂, hlo2, hlim2, hd2⟩ (hev_lt hlim1 hlim2 hlt)
  · rcases lt_trichotomy h₁ h₂ with hh | rfl | hh
    · refine HasZeroTempDichotomy.max_of_ev_le ⟨β₁, h₂, hlo2, hlim2, hd2⟩ ?_
      have hlt' : Tendsto (fun t ↦ (F₂ t - t * β₁) - (F₁ t - t * β₁)) atTop (𝓝 (h₂ - h₁)) :=
        hlim2.sub hlim1
      exact (hlt'.eventually (lt_mem_nhds (sub_pos.mpr hh))).mono fun t ht ↦ by linarith
    · refine ⟨β₁, h₁, fun t ht ↦ (hlo1 t ht).trans (le_max_left _ _), ?_, ?_⟩
      · have hrew : (fun t ↦ max (F₁ t) (F₂ t) - t * β₁) =
            fun t ↦ max (F₁ t - t * β₁) (F₂ t - t * β₁) :=
          funext fun t ↦ (max_sub_sub_right _ _ _).symm
        rw [hrew]; simpa using hlim1.max hlim2
      · rcases hd1 with ha1 | ⟨c, hc, α, hα, hg1⟩
        · rcases hd2 with ha2 | ⟨c, hc, α, hα, hg2⟩
          · left; exact (ha1.and ha2).mono fun t ⟨e1, e2⟩ ↦ by
              dsimp; rw [e1, e2, max_self]
          · right; exact ⟨c, hc, α, hα, hg2.mono fun t ht ↦
              ht.trans (by linarith [le_max_right (F₁ t) (F₂ t)])⟩
        · right; exact ⟨c, hc, α, hα, hg1.mono fun t ht ↦
            ht.trans (by linarith [le_max_left (F₁ t) (F₂ t)])⟩
    · have hlt' : Tendsto (fun t ↦ (F₁ t - t * β₁) - (F₂ t - t * β₁)) atTop (𝓝 (h₁ - h₂)) :=
        hlim1.sub hlim2
      have hle : ∀ᶠ t in atTop, F₂ t ≤ F₁ t :=
        (hlt'.eventually (lt_mem_nhds (sub_pos.mpr hh))).mono fun t ht ↦ by linarith
      simpa [max_comm] using
        HasZeroTempDichotomy.max_of_ev_le ⟨β₁, h₁, hlo1, hlim1, hd1⟩ hle
  · simpa [max_comm] using
      HasZeroTempDichotomy.max_of_ev_le ⟨β₁, h₁, hlo1, hlim1, hd1⟩ (hev_lt hlim2 hlim1 hgt)


/-- Transitivity of positivity for powers of a real transition matrix. -/
lemma pow_transitionMatrix_pos_mul {A : Type*} [Fintype A] [DecidableEq A]
    {T : A → A → Prop} {m n : ℕ} {a b c : A}
    (h1 : 0 < (Matrix.transitionMatrix ℝ T ^ m) a b)
    (h2 : 0 < (Matrix.transitionMatrix ℝ T ^ n) b c) :
    0 < (Matrix.transitionMatrix ℝ T ^ (m + n)) a c :=
  Matrix.pow_add_apply_pos (Matrix.transitionMatrix_nonneg ℝ T) h1 h2

/-- Frobenius cyclic-class decomposition data for an irreducible transition relation `T`. -/
private structure CyclicBlockData {ι : Type*} [Fintype ι] [DecidableEq ι] (T : ι → ι → Prop) where
  a₀ : ι
  d : ℕ
  hd_pos : 0 < d
  K₀ : ℕ
  hSchur : ∀ k : ℕ, K₀ ≤ k → 0 < k * d ∧ 0 < (Matrix.transitionMatrix ℝ T ^ (k * d)) a₀ a₀
  wf : ι → ℕ
  hwf : ∀ a, 0 < wf a ∧ 0 < (Matrix.transitionMatrix ℝ T ^ wf a) a₀ a
  wt : ι → ℕ
  hwt : ∀ a, 0 < wt a ∧ 0 < (Matrix.transitionMatrix ℝ T ^ wt a) a a₀
  hcls_a₀ : wf a₀ % d = 0
  hcls_walk : ∀ {a b : ι} {n : ℕ}, 0 < (Matrix.transitionMatrix ℝ T ^ n) a b →
    (wf a % d + n) % d = wf b % d
  pred : ι → ι
  hpred : ∀ a, T (pred a) a

namespace CyclicBlockData

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → ι → Prop}

private abbrev cls (D : CyclicBlockData T) (a : ι) : ℕ := D.wf a % D.d

private lemma cls_a₀ (D : CyclicBlockData T) : D.cls D.a₀ = 0 := D.hcls_a₀

private lemma cls_walk (D : CyclicBlockData T) {a b : ι} {n : ℕ}
    (hw : 0 < (Matrix.transitionMatrix ℝ T ^ n) a b) :
    (D.cls a + n) % D.d = D.cls b := D.hcls_walk hw

private lemma hcls_lt (D : CyclicBlockData T) (a : ι) : D.cls a < D.d :=
  Nat.mod_lt _ D.hd_pos

private lemma hcls_step (D : CyclicBlockData T) {a b : ι} (hab : T a b) :
    (D.cls a + 1) % D.d = D.cls b :=
  D.cls_walk (by simp [hab])

private noncomputable def ofIrreducible (hirr : (Matrix.transitionMatrix ℝ T).IsIrreducible)
    [Nonempty (OneSidedMarkovSpace T)] : CyclicBlockData T := by
  classical
  have hnn := Matrix.transitionMatrix_nonneg ℝ T
  have hirr' := (Matrix.isIrreducible_iff_exists_pow_pos hnn).mp hirr
  let a₀ : ι := (Classical.arbitrary (OneSidedMarkovSpace T)).val 0
  let Cyc : Set ℕ := {n : ℕ | 0 < n ∧ 0 < (Matrix.transitionMatrix ℝ T ^ n) a₀ a₀}
  have hCyc_add : ∀ m ∈ Cyc, ∀ n ∈ Cyc, m + n ∈ Cyc := fun m hm n hn ↦
    ⟨Nat.add_pos_left hm.1 n, Matrix.pow_add_apply_pos hnn hm.2 hn.2⟩
  let d : ℕ := Nat.setGcd Cyc
  have hd_pos : 0 < d := by
    obtain ⟨n, hn, hp⟩ := hirr' a₀ a₀
    exact Nat.pos_of_ne_zero fun h0 ↦ hn.ne' (Nat.setGcd_eq_zero_iff.mp h0 (⟨hn, hp⟩ : n ∈ Cyc))
  have hd_dvd : ∀ n ∈ Cyc, d ∣ n := fun _ hn ↦ Nat.setGcd_dvd_of_mem hn
  have hev := Filter.eventually_atTop.mp (Nat.eventually_mem_of_setGcd_dvd hCyc_add)
  let K₀ : ℕ := hev.choose
  have hSchur : ∀ k : ℕ, K₀ ≤ k → k * d ∈ Cyc := fun k hk ↦
    hev.choose_spec (k * d) (hk.trans (Nat.le_mul_of_pos_right k hd_pos)) (dvd_mul_left d k)
  let wf (a : ι) : ℕ := (hirr' a₀ a).choose
  have hwf (a : ι) : 0 < wf a ∧ 0 < (Matrix.transitionMatrix ℝ T ^ wf a) a₀ a :=
    (hirr' a₀ a).choose_spec
  let wt (a : ι) : ℕ := (hirr' a a₀).choose
  have hwt (a : ι) : 0 < wt a ∧ 0 < (Matrix.transitionMatrix ℝ T ^ wt a) a a₀ :=
    (hirr' a a₀).choose_spec
  have hex_pred (a : ι) : ∃ b : ι, T b a := by
    obtain ⟨n, hn, hpos⟩ := hirr' a₀ a
    obtain ⟨v, hv, _, hvl⟩ := exists_isMarkovWord_of_pow_pos hpos
    refine ⟨v ⟨n - 1, by omega⟩, ?_⟩
    have hst := hv ⟨n - 1, by omega⟩
    have hlast : (⟨n - 1, by omega⟩ : Fin n).succ = Fin.last n := Fin.ext (by simp; omega)
    rwa [hlast, hvl] at hst
  exact
    { a₀, d, hd_pos, K₀, hSchur, wf, hwf, wt, hwt
      hcls_a₀ := Nat.mod_eq_zero_of_dvd (hd_dvd (wf a₀) (hwf a₀))
      hcls_walk := fun {a b n} hw ↦ by
        have h1 : d ∣ wf a + n + wt b := hd_dvd _ ⟨by have := (hwf a).1; omega,
          Matrix.pow_add_apply_pos hnn (Matrix.pow_add_apply_pos hnn (hwf a).2 hw) (hwt b).2⟩
        have h2 : d ∣ wf b + wt b := hd_dvd _ ⟨by have := (hwf b).1; omega,
          Matrix.pow_add_apply_pos hnn (hwf b).2 (hwt b).2⟩
        have hm1 : (wf a + n + wt b) % d = (wf b + wt b) % d := by
          rw [Nat.mod_eq_zero_of_dvd h1, Nat.mod_eq_zero_of_dvd h2]
        have hme := Nat.ModEq.add_right_cancel' (wt b) hm1
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact hme
      pred := fun a ↦ (hex_pred a).choose
      hpred := fun a ↦ (hex_pred a).choose_spec }

/-- Length-`D.d` admissible blocks starting in cyclic class `0`. -/
private abbrev Block (D : CyclicBlockData T) :=
  {u : Fin D.d → ι //
    (∀ j : ℕ, (hj : j + 1 < D.d) → T (u ⟨j, by omega⟩) (u ⟨j + 1, hj⟩)) ∧
      D.cls (u ⟨0, D.hd_pos⟩) = 0}

/-- Induced block transition relation on `D.Block`. -/
private def TBlock (D : CyclicBlockData T) (u v : D.Block) : Prop :=
  T (u.val ⟨D.d - 1, Nat.sub_lt D.hd_pos one_pos⟩) (v.val ⟨0, D.hd_pos⟩)

private lemma cls_block (D : CyclicBlockData T) (u : D.Block) (j : ℕ) (hj : j < D.d) :
    D.cls (u.val ⟨j, hj⟩) = j % D.d := by
  induction j with
  | zero => simpa using u.property.2
  | succ k ih =>
    have hk : k < D.d := by omega
    have hst := D.hcls_step (u.property.1 k hj)
    rw [ih hk] at hst
    rw [← hst, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private lemma isPrimitive_TBlock (D : CyclicBlockData T) [Fintype D.Block] [DecidableEq D.Block] :
    (Matrix.transitionMatrix ℝ D.TBlock).IsPrimitive := by
  have hd_pos := D.hd_pos
  let maxPair : ℕ := Finset.univ.sup fun p : ι × ι ↦ D.wt p.1 + D.wf p.2
  let Mpow : ℕ := maxPair + D.K₀ + 1
  refine ⟨Matrix.transitionMatrix_nonneg ℝ D.TBlock, Mpow + 1, Nat.succ_pos _, fun u v ↦ ?_⟩
  let a := u.val ⟨D.d - 1, by omega⟩; let b := v.val ⟨0, D.hd_pos⟩
  have hca : D.cls a = (D.d - 1) % D.d := D.cls_block u (D.d - 1) (by omega)
  have hcb : D.cls b = 0 := v.property.2
  have hwt_mod : (D.d - 1 + D.wt a) % D.d = 0 := by
    have h := D.cls_walk (D.hwt a).2
    rw [hca, D.cls_a₀] at h
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at h; exact h
  have hd_wt : D.d ∣ D.wt a - 1 := by
    have hw1 : 1 ≤ D.wt a := (D.hwt a).1
    have : D.d - 1 + D.wt a = D.d + (D.wt a - 1) := by omega
    rw [this, Nat.add_mod_left] at hwt_mod; exact Nat.dvd_of_mod_eq_zero hwt_mod
  have hd_wf : D.d ∣ D.wf b := Nat.dvd_of_mod_eq_zero hcb
  obtain ⟨q₁, hq₁⟩ := hd_wt; obtain ⟨q₂, hq₂⟩ := hd_wf
  let q := q₁ + q₂
  have hq_eq : q * D.d = (D.wt a - 1) + D.wf b := by
    dsimp [q]; rw [add_mul, mul_comm q₁ D.d, mul_comm q₂ D.d, ← hq₁, ← hq₂]
  have hq_le : q ≤ maxPair := by
    have h1 : q ≤ q * D.d := Nat.le_mul_of_pos_right q D.hd_pos
    have h2 : (D.wt a - 1) + D.wf b ≤ D.wt a + D.wf b := by omega
    have h3 : D.wt a + D.wf b ≤ maxPair :=
      Finset.le_sup (f := fun p : ι × ι ↦ D.wt p.1 + D.wf p.2) (Finset.mem_univ (a, b))
    omega
  have hcyc_pos : 0 < (Matrix.transitionMatrix ℝ T ^ ((Mpow - q) * D.d)) D.a₀ D.a₀ :=
    (D.hSchur (Mpow - q) (by omega)).2
  have hlen : D.wt a + (Mpow - q) * D.d + D.wf b = Mpow * D.d + 1 := by
    have hw1 : 1 ≤ D.wt a := (D.hwt a).1
    have hqM : q ≤ Mpow := by omega
    have : (Mpow - q) * D.d + q * D.d = Mpow * D.d := by rw [← add_mul, Nat.sub_add_cancel hqM]
    omega
  have hwalk_pos : 0 < (Matrix.transitionMatrix ℝ T ^ (Mpow * D.d + 1)) a b := by
    rw [← hlen]
    have hnn := Matrix.transitionMatrix_nonneg ℝ T
    exact Matrix.pow_add_apply_pos hnn (Matrix.pow_add_apply_pos hnn (D.hwt a).2 hcyc_pos)
      (D.hwf b).2
  obtain ⟨wp, hwp, hwp0, hwpLast⟩ := exists_isMarkovWord_of_pow_pos hwalk_pos
  have hwp_cls (i : ℕ) (hi : i ≤ Mpow) :
      D.cls (wp ⟨1 + i * D.d, by have := Nat.mul_le_mul_right D.d hi; omega⟩) = 0 := by
    have hiM : i * D.d ≤ Mpow * D.d := Nat.mul_le_mul_right D.d hi
    have hw0 : 0 < (Matrix.transitionMatrix ℝ T ^ (1 + i * D.d)) a
        (wp ⟨1 + i * D.d, by omega⟩) :=
      pow_transitionMatrix_pos_of_isMarkovWord
        (fun j : Fin (1 + i * D.d + 1) ↦ wp ⟨j.val, by have := j.isLt; omega⟩)
        (fun j ↦ hwp ⟨j.val, by have := j.isLt; omega⟩) hwp0 rfl
    have hc := D.cls_walk hw0; rw [hca] at hc
    have hmod : ((D.d - 1) % D.d + (1 + i * D.d)) % D.d = 0 := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show D.d - 1 + (1 + i * D.d) = (i + 1) * D.d by
        rw [add_mul, one_mul]; omega, Nat.mul_mod_left]
    exact hc.symm.trans hmod
  let mid (i : ℕ) : D.Block :=
    if hi : i < Mpow then
      ⟨fun j ↦ wp ⟨1 + i * D.d + j.val, by
          have := Nat.mul_le_mul_right D.d hi; rw [Nat.succ_mul] at this; have := j.isLt; omega⟩,
        fun j hj ↦ by
          have hle : (i + 1) * D.d ≤ Mpow * D.d := Nat.mul_le_mul_right D.d hi
          rw [Nat.succ_mul] at hle
          simpa [Nat.add_assoc] using hwp ⟨1 + i * D.d + j, by omega⟩,
        by simpa [add_zero] using hwp_cls i hi.le⟩
    else u
  have hmid_val {i : ℕ} (hi : i < Mpow) (j : Fin D.d) :
      (mid i).val j = wp ⟨1 + i * D.d + j.val, by
        have := Nat.mul_le_mul_right D.d hi; rw [Nat.succ_mul] at this; have := j.isLt; omega⟩ := by
    simp only [mid, hi, ↓reduceDIte]
  let blkWalk : Fin (Mpow + 1 + 1) → D.Block := fun k ↦
    if k.val = 0 then u else if k.val ≤ Mpow then mid (k.val - 1) else v
  have hblk_zero : blkWalk 0 = u := by simp [blkWalk]
  have hblk_last : blkWalk (Fin.last (Mpow + 1)) = v := by simp [blkWalk]
  have hblk_mid {j : Fin (Mpow + 1 + 1)} (hj0 : j.val ≠ 0) (hjle : j.val ≤ Mpow) :
      blkWalk j = mid (j.val - 1) := by simp only [blkWalk, hj0, hjle, ↓reduceIte]
  have hblk_end {j : Fin (Mpow + 1 + 1)} (hj0 : j.val ≠ 0) (hjnle : ¬ j.val ≤ Mpow) :
      blkWalk j = v := by simp only [blkWalk, hj0, hjnle, ↓reduceIte]
  refine pow_transitionMatrix_pos_of_isMarkovWord blkWalk (fun k ↦ ?_) hblk_zero hblk_last
  dsimp only [TBlock]
  by_cases hk0 : k.val = 0
  · have hc1 : k.castSucc = 0 := Fin.ext hk0
    rw [hc1, hblk_zero, hblk_mid (by simp) (by simp [hk0]; omega)]
    have hs1 : k.succ.val - 1 = 0 := by simp [hk0]
    rw [hs1, hmid_val (by omega : 0 < Mpow)]
    have hst := hwp ⟨0, by omega⟩
    have h0 : wp 0 = u.val ⟨D.d - 1, by omega⟩ := hwp0
    have h1 : (⟨0, by omega⟩ : Fin (Mpow * D.d + 1)).succ =
        ⟨1 + 0 * D.d + 0, by omega⟩ := Fin.ext (by simp)
    rw [← h0]; exact h1 ▸ hst
  · by_cases hklt : k.val < Mpow
    · have hk1lt : k.val - 1 < Mpow := by omega
      have hkmul : k.val * D.d ≤ Mpow * D.d := Nat.mul_le_mul_right D.d hklt.le
      have hk1mul : (k.val - 1 + 1) * D.d ≤ Mpow * D.d := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ k.val)]; exact hkmul
      rw [Nat.succ_mul] at hk1mul
      rw [hblk_mid (by simpa using hk0) (by simp; omega), hblk_mid (by simp) (by simp; omega)]
      simp only [Fin.val_castSucc, Fin.val_succ, Nat.add_sub_cancel]
      rw [hmid_val hk1lt, hmid_val hklt]
      have hidx : 1 + (k.val - 1) * D.d + (D.d - 1) + 1 = 1 + k.val * D.d := by
        cases hkv : k.val with | zero => omega | succ m => simp [Nat.succ_mul]; omega
      have hst := hwp ⟨1 + (k.val - 1) * D.d + (D.d - 1), by omega⟩
      have harg : (⟨1 + (k.val - 1) * D.d + (D.d - 1), by omega⟩ : Fin (Mpow * D.d + 1)).succ =
          ⟨1 + k.val * D.d + 0, by omega⟩ := Fin.ext (by simp; omega)
      exact harg ▸ hst
    · have hkeq : k.val = Mpow := by have := k.isLt; omega
      have hMlt : Mpow - 1 < Mpow := by omega
      have hMmul : (Mpow - 1 + 1) * D.d = Mpow * D.d := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ Mpow)]
      rw [Nat.succ_mul] at hMmul
      rw [hblk_mid (by simpa using hk0) (by simp [hkeq]), hblk_end (by simp) (by simp [hkeq])]
      simp only [Fin.val_castSucc, hkeq]; rw [hmid_val hMlt]
      have hidx : 1 + (Mpow - 1) * D.d + (D.d - 1) = Mpow * D.d := by omega
      have hst := hwp ⟨Mpow * D.d, by omega⟩
      have hlast : (⟨Mpow * D.d, by omega⟩ : Fin (Mpow * D.d + 1)).succ =
          Fin.last (Mpow * D.d + 1) := Fin.ext (by simp)
      rw [hlast, hwpLast] at hst
      have harg : (⟨1 + (Mpow - 1) * D.d + (D.d - 1), by omega⟩ : Fin (Mpow * D.d + 2)) =
          (⟨Mpow * D.d, by omega⟩ : Fin (Mpow * D.d + 1)).castSucc := Fin.ext (by simp [hidx])
      rw [harg]; exact hst

/-- Flatten a sequence of length-`D.d` blocks to a sequence in `OneSidedMarkovSpace T`. -/
private def flatten (D : CyclicBlockData T) (y : OneSidedMarkovSpace D.TBlock) :
    OneSidedMarkovSpace T :=
  ⟨fun n ↦ (y.val (n / D.d)).val ⟨n % D.d, Nat.mod_lt n D.hd_pos⟩, fun n ↦ by
    have hd_pos := D.hd_pos
    dsimp only
    by_cases h : n % D.d + 1 < D.d
    · have hn : n + 1 = D.d * (n / D.d) + (n % D.d + 1) := by have := Nat.div_add_mod n D.d; omega
      have hd1 : (n + 1) / D.d = n / D.d := by
        rw [hn, Nat.mul_add_div D.hd_pos, Nat.div_eq_of_lt h, add_zero]
      have hm1 : (n + 1) % D.d = n % D.d + 1 := by
        rw [hn, Nat.mul_add_mod, Nat.mod_eq_of_lt h]
      have h1 : (y.val ((n + 1) / D.d)).val ⟨(n + 1) % D.d, Nat.mod_lt _ D.hd_pos⟩ =
          (y.val (n / D.d)).val ⟨n % D.d + 1, h⟩ := by
        rw [hd1]; exact congrArg (y.val (n / D.d)).val (Fin.ext hm1)
      rw [h1]; exact (y.val (n / D.d)).property.1 (n % D.d) h
    · have hme : n % D.d = D.d - 1 := by have := Nat.mod_lt n D.hd_pos; omega
      have hn1 : n + 1 = (n / D.d + 1) * D.d := by
        have := Nat.div_add_mod' n D.d; rw [add_mul, one_mul]; omega
      have hd1 : (n + 1) / D.d = n / D.d + 1 := by rw [hn1, Nat.mul_div_cancel _ D.hd_pos]
      have hm1 : (n + 1) % D.d = 0 := by rw [hn1, Nat.mul_mod_left]
      have h0 : (y.val (n / D.d)).val ⟨n % D.d, Nat.mod_lt n D.hd_pos⟩ =
          (y.val (n / D.d)).val ⟨D.d - 1, by omega⟩ := congrArg (y.val (n / D.d)).val (Fin.ext hme)
      have h1 : (y.val ((n + 1) / D.d)).val ⟨(n + 1) % D.d, Nat.mod_lt _ D.hd_pos⟩ =
          (y.val (n / D.d + 1)).val ⟨0, D.hd_pos⟩ := by
        rw [hd1]; exact congrArg (y.val (n / D.d + 1)).val (Fin.ext hm1)
      rw [h0, h1]; exact y.property (n / D.d)⟩

private lemma flatten_shift (D : CyclicBlockData T) (y : OneSidedMarkovSpace D.TBlock) (k : ℕ) :
    (oneSidedMarkovShift T)^[k * D.d] (D.flatten y) =
      D.flatten ((oneSidedMarkovShift D.TBlock)^[k] y) := by
  ext n; rw [oneSidedMarkovShift_iterate_val_apply]
  dsimp only [flatten]
  have hd1 : (n + k * D.d) / D.d = n / D.d + k := Nat.add_mul_div_right n k D.hd_pos
  have hm1 : (n + k * D.d) % D.d = n % D.d := Nat.add_mul_mod_self_right n k D.d
  rw [hd1, oneSidedMarkovShift_iterate_val_apply]
  exact congrArg (y.val (n / D.d + k)).val (Fin.ext hm1)

/-- Induced length-`D.d` block Birkhoff sum potential on `OneSidedMarkovSpace D.TBlock`. -/
private def blockPotential (D : CyclicBlockData T) (φ : OneSidedMarkovSpace T → ℝ)
    (y : OneSidedMarkovSpace D.TBlock) : ℝ :=
  birkhoffSum (oneSidedMarkovShift T) φ D.d (D.flatten y)

private lemma isOneSidedHolder_blockPotential (D : CyclicBlockData T) {ρ : ℝ} (hρ0 : 0 < ρ)
    {φ : OneSidedMarkovSpace T → ℝ} (hφ : IsOneSidedHolder ρ φ) :
    IsOneSidedHolder ρ (D.blockPotential φ) := by
  have hMφ : ∀ y, |φ y| ≤ oneSidedSupNorm φ := abs_apply_le_oneSidedSupNorm hφ
  let Mφ := oneSidedSupNorm φ; let Cφ := oneSidedHolderSeminorm ρ φ
  have hΦ_bd (y : OneSidedMarkovSpace D.TBlock) : |D.blockPotential φ y| ≤ (D.d : ℝ) * Mφ := by
    dsimp only [blockPotential]; rw [birkhoffSum]
    calc |∑ j ∈ Finset.range D.d, φ ((oneSidedMarkovShift T)^[j] (D.flatten y))|
        ≤ ∑ j ∈ Finset.range D.d, |φ ((oneSidedMarkovShift T)^[j] (D.flatten y))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range D.d, Mφ := Finset.sum_le_sum fun j _ ↦ hMφ _
      _ = (D.d : ℝ) * Mφ := by simp [nsmul_eq_mul]
  have hM_nn : 0 ≤ (D.d : ℝ) * Mφ := mul_nonneg (Nat.cast_nonneg D.d) (oneSidedSupNorm_nonneg φ)
  have hC_nn : 0 ≤ max (2 * (D.d : ℝ) * Mφ) ((D.d : ℝ) * Cφ) :=
    le_max_of_le_right (mul_nonneg (Nat.cast_nonneg D.d) (oneSidedHolderSeminorm_nonneg hρ0 φ))
  refine (isOneSidedHolder_of_bounds hρ0 hM_nn hC_nn hΦ_bd (fun n y₁ y₂ hagree ↦ ?_)).1
  cases n with
  | zero =>
    rw [pow_zero, mul_one]
    have h1 := hΦ_bd y₁; have h2 := hΦ_bd y₂
    have hle := le_max_left (2 * (D.d : ℝ) * Mφ) ((D.d : ℝ) * Cφ)
    linarith [abs_sub (D.blockPotential φ y₁) (D.blockPotential φ y₂)]
  | succ m =>
    dsimp only [blockPotential]; rw [birkhoffSum, birkhoffSum, ← Finset.sum_sub_distrib]
    have hag : ∀ j ∈ Finset.range D.d,
        |φ ((oneSidedMarkovShift T)^[j] (D.flatten y₁)) -
          φ ((oneSidedMarkovShift T)^[j] (D.flatten y₂))| ≤ Cφ * ρ ^ (m + 1) := fun j hj ↦ by
      have hjd : j < D.d := Finset.mem_range.mp hj
      have hagr : OneSidedAgreesUpTo (m + 1)
          ((oneSidedMarkovShift T)^[j] (D.flatten y₁))
          ((oneSidedMarkovShift T)^[j] (D.flatten y₂)) := fun s hs ↦ by
        rw [oneSidedMarkovShift_iterate_val_apply, oneSidedMarkovShift_iterate_val_apply]
        have hlt : s + j < (m + 1) * D.d := by
          have : (m + 1) * D.d = m * D.d + D.d := by ring
          have : s ≤ m := by omega
          have : s * 1 ≤ m * D.d := by nlinarith
          nlinarith
        have hdiv : (s + j) / D.d < m + 1 := Nat.div_lt_of_lt_mul (mul_comm (m + 1) D.d ▸ hlt)
        dsimp only [flatten]; rw [hagree ((s + j) / D.d) hdiv]
      exact abs_sub_le_oneSidedHolderSeminorm_mul_pow hφ hagr
    calc |∑ j ∈ Finset.range D.d, (φ ((oneSidedMarkovShift T)^[j] (D.flatten y₁)) -
            φ ((oneSidedMarkovShift T)^[j] (D.flatten y₂)))|
        ≤ ∑ j ∈ Finset.range D.d, |φ ((oneSidedMarkovShift T)^[j] (D.flatten y₁)) -
            φ ((oneSidedMarkovShift T)^[j] (D.flatten y₂))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range D.d, (Cφ * ρ ^ (m + 1)) := Finset.sum_le_sum hag
      _ = ((D.d : ℝ) * Cφ) * ρ ^ (m + 1) := by simp [nsmul_eq_mul, mul_assoc]
      _ ≤ max (2 * (D.d : ℝ) * Mφ) ((D.d : ℝ) * Cφ) * ρ ^ (m + 1) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hρ0.le _)

private lemma birkhoffSum_blockPotential (D : CyclicBlockData T) (φ : OneSidedMarkovSpace T → ℝ)
    (k : ℕ) (z : OneSidedMarkovSpace D.TBlock) :
    birkhoffSum (oneSidedMarkovShift D.TBlock) (D.blockPotential φ) k z =
      birkhoffSum (oneSidedMarkovShift T) φ (k * D.d) (D.flatten z) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, birkhoffSum_succ_apply, birkhoffSum_add_right_apply, ih]
    congr 1; dsimp only [blockPotential]; rw [D.flatten_shift z m]

private lemma cls_prefix_mul (D : CyclicBlockData T) {k : ℕ} (y : OneSidedMarkovSpace D.TBlock)
    (w : Fin (k * D.d) → ι) (hw : IsOneSidedPrefix T (k * D.d) (D.flatten y) w) (j : Fin k) :
    D.cls (w ⟨j.val * D.d, Nat.mul_lt_mul_of_pos_right j.isLt D.hd_pos⟩) = 0 := by
  have hwalk (n : ℕ) (hn : n ≤ k * D.d) :
      0 < (Matrix.transitionMatrix ℝ T ^ (k * D.d - n))
        ((oneSidedPrefixCons w (D.flatten y) hw).val n) ((D.flatten y).val 0) := by
    refine pow_transitionMatrix_pos_of_isMarkovWord
      (fun i : Fin (k * D.d - n + 1) ↦ (oneSidedPrefixCons w (D.flatten y) hw).val (n + i.val))
      (fun i ↦ by
        simpa [Nat.add_assoc] using (oneSidedPrefixCons w (D.flatten y) hw).property (n + i.val))
      (by simp) (by dsimp; rw [show n + (k * D.d - n) = k * D.d by omega]; simp)
  have hjle : j.val * D.d ≤ k * D.d := Nat.mul_le_mul_right D.d j.isLt.le
  have hcl := D.cls_walk (hwalk (j.val * D.d) hjle)
  have hcl0 : D.cls ((D.flatten y).val 0) = 0 := by
    dsimp only [flatten]; simpa [Nat.zero_div, Nat.zero_mod] using (y.val 0).property.2
  rw [hcl0, oneSidedPrefixCons_val_of_lt w (D.flatten y) hw
    (Nat.mul_lt_mul_of_pos_right j.isLt D.hd_pos)] at hcl
  have hsub : k * D.d - j.val * D.d = (k - j.val) * D.d := (Nat.sub_mul k j.val D.d).symm
  rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (D.hcls_lt _)] at hcl
  exact hcl

private lemma isOneSidedPrefix_block_iff (D : CyclicBlockData T) {k : ℕ}
    (y : OneSidedMarkovSpace D.TBlock) (W : Fin k → D.Block) :
    IsOneSidedPrefix D.TBlock k y W ↔
      IsOneSidedPrefix T (k * D.d) (D.flatten y)
        (finBlockEquiv k D.d D.hd_pos (fun j r ↦ (W j).val r)) := by
  have hd_pos := D.hd_pos
  let toW (W : Fin k → D.Block) : Fin (k * D.d) → ι :=
    finBlockEquiv k D.d D.hd_pos (fun j r ↦ (W j).val r)
  have htoW (i : Fin (k * D.d)) :
      toW W i = (W ⟨i.val / D.d, Nat.div_lt_of_lt_mul (mul_comm k D.d ▸ i.isLt)⟩).val
        ⟨i.val % D.d, Nat.mod_lt i.val D.hd_pos⟩ := rfl
  change _ ↔ IsOneSidedPrefix T (k * D.d) (D.flatten y) (toW W)
  rw [isOneSidedPrefix_iff, isOneSidedPrefix_iff]; constructor
  · rintro ⟨h1, h2⟩; refine ⟨fun s hs ↦ ?_, fun hkd ↦ ?_⟩
    · have hs' : s < k * D.d := by omega
      have hq : s / D.d < k := Nat.div_lt_of_lt_mul (mul_comm k D.d ▸ hs')
      rw [htoW, htoW]
      by_cases hrem : s % D.d + 1 < D.d
      · have hdiv : s + 1 = D.d * (s / D.d) + (s % D.d + 1) := by
          have := Nat.div_add_mod s D.d; omega
        have hd1 : (s + 1) / D.d = s / D.d := by
          rw [hdiv, Nat.mul_add_div D.hd_pos, Nat.div_eq_of_lt hrem, add_zero]
        have hm1 : (s + 1) % D.d = s % D.d + 1 := by
          rw [hdiv, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
        have hidx : (⟨(s + 1) / D.d, Nat.div_lt_of_lt_mul (mul_comm k D.d ▸ hs)⟩ : Fin k) =
            ⟨s / D.d, hq⟩ := Fin.ext hd1
        have hrem' : (⟨(s + 1) % D.d, Nat.mod_lt _ D.hd_pos⟩ : Fin D.d) = ⟨s % D.d + 1, hrem⟩ :=
          Fin.ext hm1
        rw [hidx, hrem']; exact (W ⟨s / D.d, hq⟩).property.1 (s % D.d) hrem
      · have hme : s % D.d = D.d - 1 := by have := Nat.mod_lt s D.hd_pos; omega
        have hs1 : s + 1 = (s / D.d + 1) * D.d := by
          have := Nat.div_add_mod' s D.d; rw [add_mul, one_mul]; omega
        have hq1 : s / D.d + 1 < k := by
          by_contra hge; have := Nat.mul_le_mul_right D.d (not_lt.mp hge); omega
        have hd1 : (s + 1) / D.d = s / D.d + 1 := by rw [hs1, Nat.mul_div_cancel _ D.hd_pos]
        have hm1 : (s + 1) % D.d = 0 := by rw [hs1, Nat.mul_mod_left]
        have ha : (W ⟨s / D.d, hq⟩).val ⟨s % D.d, Nat.mod_lt s D.hd_pos⟩ =
            (W ⟨s / D.d, hq⟩).val ⟨D.d - 1, by omega⟩ :=
                congrArg (W ⟨s / D.d, hq⟩).val (Fin.ext hme)
        have hb : (W ⟨(s + 1) / D.d, Nat.div_lt_of_lt_mul (mul_comm k D.d ▸ hs)⟩).val
              ⟨(s + 1) % D.d, Nat.mod_lt _ D.hd_pos⟩ =
                  (W ⟨s / D.d + 1, hq1⟩).val ⟨0, D.hd_pos⟩ := by
          have hqeq : (⟨(s + 1) / D.d, Nat.div_lt_of_lt_mul (mul_comm k D.d ▸ hs)⟩ : Fin k) =
              ⟨s / D.d + 1, hq1⟩ := Fin.ext hd1
          rw [hqeq]; exact congrArg (W ⟨s / D.d + 1, hq1⟩).val (Fin.ext hm1)
        rw [ha, hb]; exact h1 (s / D.d) hq1
    · have hkpos : 0 < k := by cases k with | zero => simp at hkd | succ _ => exact Nat.succ_pos _
      have hk1 : k * D.d - 1 = (k - 1) * D.d + (D.d - 1) := by
        cases k with | zero => omega | succ k' => simp [Nat.succ_mul]; omega
      have hd1 : (k * D.d - 1) / D.d = k - 1 := by
        rw [hk1, mul_comm (k - 1) D.d, Nat.mul_add_div D.hd_pos,
          Nat.div_eq_of_lt (by omega : D.d - 1 < D.d), add_zero]
      have hm1 : (k * D.d - 1) % D.d = D.d - 1 := by
        rw [hk1, mul_comm (k - 1) D.d, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : D.d - 1 < D.d)]
      rw [htoW]; dsimp only [flatten]
      have hqeq : (⟨(k * D.d - 1) / D.d,
            Nat.div_lt_of_lt_mul (mul_comm k D.d ▸ Nat.sub_lt hkd Nat.one_pos)⟩ : Fin k) =
          ⟨k - 1, by omega⟩ := Fin.ext hd1
      rw [hqeq]
      have hre : (W ⟨k - 1, by omega⟩).val ⟨(k * D.d - 1) % D.d, Nat.mod_lt _ D.hd_pos⟩ =
          (W ⟨k - 1, by omega⟩).val ⟨D.d - 1, by omega⟩ :=
        congrArg (W ⟨k - 1, by omega⟩).val (Fin.ext hm1)
      rw [hre]; simpa [TBlock, Nat.zero_div, Nat.zero_mod] using h2 hkpos
  · rintro ⟨h1, h2⟩; refine ⟨fun j hj ↦ ?_, fun hk ↦ ?_⟩
    · have hs : j * D.d + (D.d - 1) + 1 < k * D.d := by
        have : (j + 1) * D.d < k * D.d := Nat.mul_lt_mul_of_pos_right hj D.hd_pos
        rw [add_mul, one_mul] at this; omega
      have hst := h1 (j * D.d + (D.d - 1)) hs
      rw [htoW, htoW] at hst
      have hd1 : (j * D.d + (D.d - 1)) / D.d = j := by
        rw [mul_comm j D.d, Nat.mul_add_div D.hd_pos,
          Nat.div_eq_of_lt (by omega : D.d - 1 < D.d), add_zero]
      have hm1 : (j * D.d + (D.d - 1)) % D.d = D.d - 1 := by
        rw [mul_comm j D.d, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : D.d - 1 < D.d)]
      have hs1 : j * D.d + (D.d - 1) + 1 = (j + 1) * D.d := by rw [add_mul, one_mul]; omega
      have hd2 : (j * D.d + (D.d - 1) + 1) / D.d = j + 1 := by
        rw [hs1, Nat.mul_div_cancel _ D.hd_pos]
      have hm2 : (j * D.d + (D.d - 1) + 1) % D.d = 0 := by rw [hs1, Nat.mul_mod_left]
      have ha : (⟨(j * D.d + (D.d - 1)) / D.d, Nat.div_lt_of_lt_mul
          (mul_comm k D.d ▸ (by omega : j * D.d + (D.d - 1) < k * D.d))⟩ : Fin k) =
        ⟨j, by omega⟩ := Fin.ext hd1
      have hb : (⟨(j * D.d + (D.d - 1) + 1) / D.d,
          Nat.div_lt_of_lt_mul (mul_comm k D.d ▸ hs)⟩ : Fin k) = ⟨j + 1, hj⟩ := Fin.ext hd2
      have hra : (⟨(j * D.d + (D.d - 1)) % D.d, Nat.mod_lt _ D.hd_pos⟩ : Fin D.d) =
          ⟨D.d - 1, by omega⟩ := Fin.ext hm1
      have hrb : (⟨(j * D.d + (D.d - 1) + 1) % D.d, Nat.mod_lt _ D.hd_pos⟩ : Fin D.d) =
          ⟨0, D.hd_pos⟩ := Fin.ext hm2
      rw [ha, hb, hra, hrb] at hst; exact hst
    · have hst := h2 (Nat.mul_pos hk D.hd_pos)
      have hk1 : k * D.d - 1 = (k - 1) * D.d + (D.d - 1) := by
        cases k with | zero => omega | succ k' => simp [Nat.succ_mul]; omega
      have hd1 : (k * D.d - 1) / D.d = k - 1 := by
        rw [hk1, mul_comm (k - 1) D.d, Nat.mul_add_div D.hd_pos,
          Nat.div_eq_of_lt (by omega : D.d - 1 < D.d), add_zero]
      have hm1 : (k * D.d - 1) % D.d = D.d - 1 := by
        rw [hk1, mul_comm (k - 1) D.d, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : D.d - 1 < D.d)]
      rw [htoW] at hst; dsimp only [flatten] at hst
      have ha : (⟨(k * D.d - 1) / D.d, Nat.div_lt_of_lt_mul
            (mul_comm k D.d ▸ Nat.sub_lt (Nat.mul_pos hk D.hd_pos) Nat.one_pos)⟩ : Fin k) =
          ⟨k - 1, by omega⟩ := Fin.ext hd1
      have hra : (⟨(k * D.d - 1) % D.d, Nat.mod_lt _ D.hd_pos⟩ : Fin D.d) =
          ⟨D.d - 1, by omega⟩ := Fin.ext hm1
      rw [ha, hra] at hst; simpa [TBlock, Nat.zero_div, Nat.zero_mod] using hst

private lemma transferOp_block_eq (D : CyclicBlockData T) [Fintype D.Block]
    (φ : OneSidedMarkovSpace T → ℝ) (t : ℝ) (k : ℕ) (y : OneSidedMarkovSpace D.TBlock) :
    (sftTransferOp D.TBlock (t • D.blockPotential φ))^[k] (fun _ ↦ 1) y =
      (sftTransferOp T (t • φ))^[k * D.d] (fun _ ↦ 1) (D.flatten y) := by
  classical
  rw [sftTransferOp_iterate_eq_sum_prefixes, sftTransferOp_iterate_eq_sum_prefixes]
  let e := finBlockEquiv (A := ι) k D.d D.hd_pos
  let toW (W : Fin k → D.Block) : Fin (k * D.d) → ι := e (fun j r ↦ (W j).val r)
  have hinj : Function.Injective toW := fun W₁ W₂ h ↦ by
    have h1 := e.injective h
    funext j; exact Subtype.ext (funext fun r ↦ congrFun (congrFun h1 j) r)
  have hsurj : ∀ w : Fin (k * D.d) → ι, IsOneSidedPrefix T (k * D.d) (D.flatten y) w →
      ∃ W : Fin k → D.Block, toW W = w := fun w hpw ↦ by
    refine ⟨fun j ↦
      ⟨fun r ↦ w ⟨j.val * D.d + r.val, by
          have := Nat.mul_le_mul_right D.d j.isLt; rw [Nat.succ_mul] at this; have :=
              r.isLt; omega⟩,
        fun r hr ↦ by
          have hst := (isOneSidedPrefix_iff.mp hpw).1 (j.val * D.d + r) (by
            have := Nat.mul_le_mul_right D.d j.isLt; rw [Nat.succ_mul] at this; omega)
          simpa [Nat.add_assoc] using hst,
        by simpa [add_zero] using D.cls_prefix_mul y w hpw j⟩, funext fun i ↦ ?_⟩
    exact congrArg w (Fin.ext (Nat.div_add_mod' i.val D.d))
  let termT (w : Fin (k * D.d) → ι) : ℝ :=
    if h : IsOneSidedPrefix T (k * D.d) (D.flatten y) w then
      Real.exp (birkhoffSum (oneSidedMarkovShift T) (t • φ) (k * D.d)
        (oneSidedPrefixCons w (D.flatten y) h)) * 1
    else 0
  have hsum_rhs : ∑ w : Fin (k * D.d) → ι, termT w =
      ∑ w ∈ Finset.univ.image toW, termT w := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun w _ hni ↦ ?_).symm
    have hnp : ¬ IsOneSidedPrefix T (k * D.d) (D.flatten y) w := fun hp ↦ by
      obtain ⟨W, rfl⟩ := hsurj w hp
      exact hni (Finset.mem_image.mpr ⟨W, Finset.mem_univ W, rfl⟩)
    simp only [termT, hnp, ↓reduceDIte]
  change _ = ∑ w : Fin (k * D.d) → ι, termT w
  rw [hsum_rhs, Finset.sum_image (f := termT) (fun _ _ _ _ h ↦ hinj h)]
  refine Finset.sum_congr rfl fun W _ ↦ ?_
  dsimp only [termT]
  by_cases hW : IsOneSidedPrefix D.TBlock k y W
  · have hw : IsOneSidedPrefix T (k * D.d) (D.flatten y) (toW W) :=
      (D.isOneSidedPrefix_block_iff y W).mp hW
    simp only [hW, hw, ↓reduceDIte, mul_one]; congr 1
    have hflat_cons : D.flatten (oneSidedPrefixCons W y hW) =
        oneSidedPrefixCons (toW W) (D.flatten y) hw := by
      ext n
      by_cases hn : n < k * D.d
      · have hdiv : n / D.d < k := Nat.div_lt_of_lt_mul (mul_comm k D.d ▸ hn)
        rw [oneSidedPrefixCons_val_of_lt (toW W) (D.flatten y) hw hn]
        dsimp only [flatten]
        rw [oneSidedPrefixCons_val_of_lt W y hW hdiv]; rfl
      · have hge : k ≤ n / D.d := (Nat.le_div_iff_mul_le D.hd_pos).mpr (not_lt.mp hn)
        rw [oneSidedPrefixCons_val_of_ge (toW W) (D.flatten y) hw (not_lt.mp hn)]
        dsimp only [flatten]
        rw [oneSidedPrefixCons_val_of_ge W y hW hge]
        have hd1 : (n - k * D.d) / D.d = n / D.d - k := by
          have := Nat.add_mul_div_right (n - k * D.d) k D.hd_pos
          rw [Nat.sub_add_cancel (not_lt.mp hn)] at this; omega
        have hm1 : (n - k * D.d) % D.d = n % D.d := by
          have := Nat.add_mul_mod_self_right (n - k * D.d) k D.d
          rw [Nat.sub_add_cancel (not_lt.mp hn)] at this; exact this.symm
        rw [hd1]; exact congrArg (y.val (n / D.d - k)).val (Fin.ext hm1.symm)
    rw [TauCeti.birkhoffSum_smul_apply, TauCeti.birkhoffSum_smul_apply, ← hflat_cons]
    exact congrArg (t • ·) (D.birkhoffSum_blockPotential φ k (oneSidedPrefixCons W y hW))
  · have hw : ¬ IsOneSidedPrefix T (k * D.d) (D.flatten y) (toW W) :=
      mt (D.isOneSidedPrefix_block_iff y W).mpr hW
    simp only [hW, hw, ↓reduceDIte]

private lemma exists_unflatten_shift (D : CyclicBlockData T) (x : OneSidedMarkovSpace T) :
    ∃ y : OneSidedMarkovSpace D.TBlock,
      D.flatten y = (oneSidedMarkovShift T)^[(D.d - D.cls (x.val 0)) % D.d] x := by
  have hd_pos := D.hd_pos
  let s := (D.d - D.cls (x.val 0)) % D.d
  let x' := (oneSidedMarkovShift T)^[s] x
  have hwalk_of (z : OneSidedMarkovSpace T) (n : ℕ) :
      0 < (Matrix.transitionMatrix ℝ T ^ n) (z.val 0) (z.val n) := by
    induction n with
    | zero => simp
    | succ r ih =>
      exact Matrix.pow_add_apply_pos (Matrix.transitionMatrix_nonneg ℝ T) ih
        (by simp [z.property r])
  have hx'_cls : D.cls (x'.val 0) = 0 := by
    have hc := D.cls_walk (hwalk_of x s)
    have hcl : D.cls (x.val 0) < D.d := D.hcls_lt _
    dsimp only [x']; rw [oneSidedMarkovShift_iterate_val_apply, zero_add, ← hc]
    dsimp only [s]; rw [Nat.add_mod_mod, Nat.add_sub_cancel' hcl.le, Nat.mod_self]
  refine ⟨⟨fun j ↦
      ⟨fun r ↦ x'.val (j * D.d + r.val),
        ⟨fun r _ ↦ by simpa [Nat.add_assoc] using x'.property (j * D.d + r), by
          have hc := D.cls_walk (hwalk_of x' (j * D.d))
          rw [hx'_cls, zero_add, Nat.mul_mod_left] at hc
          simpa [add_zero] using hc.symm⟩⟩,
      fun j ↦ by
        dsimp only [TBlock]
        have : j * D.d + (D.d - 1) + 1 = (j + 1) * D.d + 0 := by rw [add_mul, one_mul]; omega
        simpa [this] using x'.property (j * D.d + (D.d - 1))⟩, ?_⟩
  ext n; dsimp only [flatten]; exact congrArg x'.val (Nat.div_add_mod' n D.d)

private lemma transferOp_le_mul_shift (D : CyclicBlockData T) {φ : OneSidedMarkovSpace T → ℝ}
    {Mφ : ℝ} (hMφ : ∀ y, |φ y| ≤ Mφ) (t : ℝ) {k : ℕ} (hk : 1 ≤ k) (x : OneSidedMarkovSpace T) :
    let s := (D.d - D.cls (x.val 0)) % D.d
    (sftTransferOp T (t • φ))^[k * D.d] (fun _ ↦ 1) x ≤
      Real.exp (|t| * (D.d : ℝ) * Mφ) *
        (sftTransferOp T (t • φ))^[(k + 1) * D.d] (fun _ ↦ 1) ((oneSidedMarkovShift T)^[s] x) := by
  classical
  intro s
  let x' := (oneSidedMarkovShift T)^[s] x
  have hs_lt : s < D.d := Nat.mod_lt _ D.hd_pos
  rw [sftTransferOp_iterate_eq_sum_prefixes, sftTransferOp_iterate_eq_sum_prefixes, Finset.mul_sum]
  let p := D.d - s
  have hkd_pos : 0 < k * D.d := Nat.mul_pos (by omega) D.hd_pos
  have hps : p + k * D.d + s = (k + 1) * D.d := by rw [add_mul, one_mul]; omega
  let extW (w : Fin (k * D.d) → ι) : Fin ((k + 1) * D.d) → ι := fun i ↦
    if h1 : i.val < p then D.pred^[p - i.val] (w ⟨0, hkd_pos⟩)
    else if h2 : i.val < p + k * D.d then w ⟨i.val - p, by omega⟩
    else x.val (i.val - (p + k * D.d))
  have hextW_lt (w : Fin (k * D.d) → ι) {i : Fin ((k + 1) * D.d)} (h1 : i.val < p) :
      extW w i = D.pred^[p - i.val] (w ⟨0, hkd_pos⟩) := by simp only [extW, h1, ↓reduceDIte]
  have hextW_mid (w : Fin (k * D.d) → ι) {i : Fin ((k + 1) * D.d)}
      (h1 : ¬ i.val < p) (h2 : i.val < p + k * D.d) :
      extW w i = w ⟨i.val - p, by omega⟩ := by simp only [extW, h1, h2, ↓reduceDIte]
  have hextW_ge (w : Fin (k * D.d) → ι) {i : Fin ((k + 1) * D.d)}
      (h1 : ¬ i.val < p) (h2 : ¬ i.val < p + k * D.d) :
      extW w i = x.val (i.val - (p + k * D.d)) := by simp only [extW, h1, h2, ↓reduceDIte]
  have hinj : Function.Injective extW := fun w₁ w₂ h ↦ funext fun j ↦ by
    have h0 := congrFun h ⟨p + j.val, by omega⟩
    rw [hextW_mid w₁ (by simp) (by simp), hextW_mid w₂ (by simp) (by simp)] at h0
    simpa [Nat.add_sub_cancel_left] using h0
  let gExt (v : Fin ((k + 1) * D.d) → ι) : ℝ :=
    Real.exp (|t| * (D.d : ℝ) * Mφ) *
      (if hw : IsOneSidedPrefix T ((k + 1) * D.d) x' v then
        Real.exp (birkhoffSum (oneSidedMarkovShift T) (t • φ) ((k + 1) * D.d)
          (oneSidedPrefixCons v x' hw)) * 1 else 0)
  change _ ≤ ∑ v : Fin ((k + 1) * D.d) → ι, gExt v
  calc ∑ w : Fin (k * D.d) → ι, (if hw : IsOneSidedPrefix T (k * D.d) x w then
          Real.exp (birkhoffSum (oneSidedMarkovShift T) (t • φ) (k * D.d)
            (oneSidedPrefixCons w x hw)) * 1
        else 0)
      ≤ ∑ w : Fin (k * D.d) → ι, gExt (extW w) := by
        refine Finset.sum_le_sum fun w _ ↦ ?_
        dsimp only [gExt]
        by_cases hw : IsOneSidedPrefix T (k * D.d) x w
        · have hext : IsOneSidedPrefix T ((k + 1) * D.d) x' (extW w) := by
            rw [isOneSidedPrefix_iff]; refine ⟨fun i hi ↦ ?_, fun _ ↦ ?_⟩
            · by_cases h1 : i + 1 < p
              · rw [hextW_lt w (by simp; omega), hextW_lt w (by simp; omega)]
                dsimp only
                rw [show p - i = (p - (i + 1)) + 1 by omega, Function.iterate_succ_apply']
                exact D.hpred _
              · by_cases h1e : i + 1 = p
                · rw [hextW_lt w (by simp; omega), hextW_mid w (by simp; omega) (by simp; omega)]
                  dsimp only; rw [show p - i = 1 by omega, Function.iterate_one]
                  simpa [h1e] using D.hpred (w ⟨0, hkd_pos⟩)
                · by_cases h2 : i + 1 < p + k * D.d
                  · rw [hextW_mid w (by simp; omega) (by simp; omega),
                      hextW_mid w (by simp; omega) (by simp; omega)]
                    dsimp only
                    simpa [show i + 1 - p = i - p + 1 by omega] using
                      (isOneSidedPrefix_iff.mp hw).1 (i - p) (by omega)
                  · by_cases h2e : i + 1 = p + k * D.d
                    · rw [hextW_mid w (by simp; omega) (by simp; omega),
                        hextW_ge w (by simp; omega) (by simp; omega)]
                      dsimp only
                      simpa [h2e, show i - p = k * D.d - 1 by omega] using
                        (isOneSidedPrefix_iff.mp hw).2 hkd_pos
                    · rw [hextW_ge w (by simp; omega) (by simp; omega),
                        hextW_ge w (by simp; omega) (by simp; omega)]
                      dsimp only
                      rw [show i + 1 - (p + k * D.d) = (i - (p + k * D.d)) + 1 by omega]
                      exact x.property _
            · by_cases hs0 : s = 0
              · rw [hextW_mid w (by simp; omega) (by simp; omega)]
                dsimp only [x']; rw [hs0, Function.iterate_zero_apply]
                simpa [show (k + 1) * D.d - 1 - p = k * D.d - 1 by omega] using
                  (isOneSidedPrefix_iff.mp hw).2 hkd_pos
              · rw [hextW_ge w (by simp; omega) (by simp; omega)]
                dsimp only [x']; rw [oneSidedMarkovShift_iterate_val_apply, zero_add]
                have : (k + 1) * D.d - 1 - (p + k * D.d) + 1 = s := by omega
                simpa [this] using x.property ((k + 1) * D.d - 1 - (p + k * D.d))
          simp only [hw, hext, ↓reduceDIte, mul_one]
          rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
          let Y := oneSidedPrefixCons (extW w) x' hext
          have hsh_p : (oneSidedMarkovShift T)^[p] Y = oneSidedPrefixCons w x hw := by
            ext n; rw [oneSidedMarkovShift_iterate_val_apply]
            by_cases hn : n < k * D.d
            · rw [oneSidedPrefixCons_val_of_lt _ _ _ (by omega : n + p < (k + 1) * D.d),
                oneSidedPrefixCons_val_of_lt _ _ _ hn, hextW_mid w (by simp) (by simp; omega)]
              exact congrArg w (Fin.ext (by simp))
            · by_cases hns : n < k * D.d + s
              · rw [oneSidedPrefixCons_val_of_lt _ _ _ (by omega : n + p < (k + 1) * D.d),
                  oneSidedPrefixCons_val_of_ge _ _ _ (not_lt.mp hn),
                  hextW_ge w (by simp) (by simp; omega)]
                dsimp only; refine congrArg x.val (Nat.sub_eq_of_eq_add ?_)
                have hle : k * D.d ≤ n := not_lt.mp hn
                calc n + p = (n - k * D.d + k * D.d) + p := by rw [Nat.sub_add_cancel hle]
                  _ = n - k * D.d + (p + k * D.d) := by rw [Nat.add_assoc, add_comm (k * D.d)]
              · rw [oneSidedPrefixCons_val_of_ge _ _ _ (by omega : (k + 1) * D.d ≤ n + p),
                  oneSidedPrefixCons_val_of_ge _ _ _ (not_lt.mp hn)]
                dsimp only [x']; rw [oneSidedMarkovShift_iterate_val_apply]
                refine congrArg x.val ?_
                have hle1 : (k + 1) * D.d ≤ n + p := by omega
                have hle2 : k * D.d ≤ n := not_lt.mp hn
                have h1 : (n + p - (k + 1) * D.d + s) + (k + 1) * D.d = n + p + s := by
                  rw [add_right_comm, Nat.sub_add_cancel hle1]
                have h2 : (n - k * D.d) + (k + 1) * D.d = n + p + s := by
                  calc (n - k * D.d) + (k + 1) * D.d
                      = (n - k * D.d) + (p + k * D.d + s) := by rw [hps]
                    _ = ((n - k * D.d) + k * D.d) + p + s := by omega
                    _ = n + p + s := by rw [Nat.sub_add_cancel hle2]
                exact Nat.add_right_cancel (h1.trans h2.symm)
          have hdecomp : birkhoffSum (oneSidedMarkovShift T) (t • φ) ((k + 1) * D.d) Y =
              birkhoffSum (oneSidedMarkovShift T) (t • φ) p Y +
              birkhoffSum (oneSidedMarkovShift T) (t • φ) (k * D.d) (oneSidedPrefixCons w x hw) +
              birkhoffSum (oneSidedMarkovShift T) (t • φ) s ((oneSidedMarkovShift T)^[k * D.d]
                (oneSidedPrefixCons w x hw)) := by
            rw [show (k + 1) * D.d = (p + k * D.d) + s by omega, birkhoffSum_add_right_apply,
              birkhoffSum_add_right_apply, hsh_p, add_comm p (k * D.d), Function.iterate_add_apply,
              hsh_p]
          have hbd (L : ℕ) (z : OneSidedMarkovSpace T) :
              |birkhoffSum (oneSidedMarkovShift T) (t • φ) L z| ≤ (L : ℝ) * (|t| * Mφ) := by
            rw [birkhoffSum]
            exact (Finset.abs_sum_le_sum_abs _ _).trans
              ((Finset.sum_le_sum fun j _ ↦ abs_smul_le hMφ t _).trans_eq (by simp [nsmul_eq_mul]))
          have h1 := (abs_le.mp (hbd p Y)).1
          have h2 := (abs_le.mp (hbd s ((oneSidedMarkovShift T)^[k * D.d]
            (oneSidedPrefixCons w x hw)))).1
          have hd_eq : (p : ℝ) + (s : ℝ) = (D.d : ℝ) := by
            exact_mod_cast (show p + s = D.d by omega)
          linarith [show (p : ℝ) * (|t| * Mφ) + (s : ℝ) * (|t| * Mφ) =
            |t| * (D.d : ℝ) * Mφ by rw [← add_mul, hd_eq]; ring]
        · simp only [hw, ↓reduceDIte]; split_ifs <;> positivity
    _ = ∑ v ∈ Finset.univ.image extW, gExt v :=
        (Finset.sum_image (f := gExt) (fun _ _ _ _ h ↦ hinj h)).symm
    _ ≤ ∑ v : Fin ((k + 1) * D.d) → ι, gExt v :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ by
          dsimp only [gExt]; split_ifs <;> positivity

private lemma pressure_eq (D : CyclicBlockData T) [Fintype D.Block]
    [Nonempty (OneSidedMarkovSpace T)] [Nonempty (OneSidedMarkovSpace D.TBlock)] {ρ : ℝ}
    (hρ0 : 0 < ρ) {φ : OneSidedMarkovSpace T → ℝ} (hφ : IsOneSidedHolder ρ φ) (t : ℝ) :
    sftTopologicalPressure T (t • φ) =
      (1 / (D.d : ℝ)) * sftTopologicalPressure D.TBlock (t • D.blockPotential φ) := by
  have hMφ : ∀ y, |φ y| ≤ oneSidedSupNorm φ := abs_apply_le_oneSidedSupNorm hφ
  let Mφ := oneSidedSupNorm φ
  have hΦ_holder := D.isOneSidedHolder_blockPotential hρ0 hφ
  have hMΦ : ∀ y, |D.blockPotential φ y| ≤ oneSidedSupNorm (D.blockPotential φ) :=
    abs_apply_le_oneSidedSupNorm hΦ_holder
  have hmul_top : Tendsto (fun k : ℕ ↦ k * D.d) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by nlinarith [D.hd_pos]⟩
  have hlo : (1 / (D.d : ℝ)) * sftTopologicalPressure D.TBlock (t • D.blockPotential φ) ≤
      sftTopologicalPressure T (t • φ) := by
    have hlimL : Tendsto (fun k : ℕ ↦
        Real.log (sftPartitionSum D.TBlock (t • D.blockPotential φ) k) / ((k * D.d : ℕ) : ℝ)) atTop
        (𝓝 ((1 / (D.d : ℝ)) * sftTopologicalPressure D.TBlock (t • D.blockPotential φ))) := by
      have h1 := (tendsto_log_sftPartitionSum_div (abs_smul_le hMΦ t)).const_mul (1 / (D.d : ℝ))
      refine h1.congr' (eventually_atTop.mpr ⟨1, fun k _ ↦ ?_⟩)
      simp only [Nat.cast_mul]; ring
    refine le_of_tendsto_of_tendsto hlimL
      ((tendsto_log_sftPartitionSum_div (abs_smul_le hMφ t)).comp hmul_top)
      (eventually_atTop.mpr ⟨1, fun k _ ↦ ?_⟩)
    have hZ : sftPartitionSum D.TBlock (t • D.blockPotential φ) k ≤
        sftPartitionSum T (t • φ) (k * D.d) := by
      rw [sftPartitionSum_def, sftPartitionSum_def]
      refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨y, rfl⟩
      dsimp only; rw [D.transferOp_block_eq φ t k y]
      exact le_csSup (bddAbove_sftTransferOp_iterate_one
        (fun z ↦ (le_abs_self _).trans (abs_smul_le hMφ t z)) (k * D.d)) ⟨D.flatten y, rfl⟩
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (sftPartitionSum_pos (abs_smul_le hMΦ t) k) hZ) (Nat.cast_nonneg _)
  have hhi : sftTopologicalPressure T (t • φ) ≤
      (1 / (D.d : ℝ)) * sftTopologicalPressure D.TBlock (t • D.blockPotential φ) := by
    have hlimR : Tendsto (fun k : ℕ ↦
        (|t| * (D.d : ℝ) * Mφ +
          Real.log (sftPartitionSum D.TBlock (t • D.blockPotential φ) (k + 1))) /
          ((k * D.d : ℕ) : ℝ)) atTop
        (𝓝 ((1 / (D.d : ℝ)) * sftTopologicalPressure D.TBlock (t • D.blockPotential φ))) := by
      have h1 : Tendsto (fun k : ℕ ↦ (|t| * (D.d : ℝ) * Mφ) / ((k * D.d : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hmul_top)
      have h2 : Tendsto (fun k : ℕ ↦
          Real.log (sftPartitionSum D.TBlock (t • D.blockPotential φ) (k + 1)) / ((k + 1 : ℕ) : ℝ))
          atTop (𝓝 (sftTopologicalPressure D.TBlock (t • D.blockPotential φ))) :=
        (tendsto_log_sftPartitionSum_div (abs_smul_le hMΦ t)).comp (tendsto_add_atTop_nat 1)
      have hratio : Tendsto (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) / ((k : ℝ) * (D.d : ℝ)))) atTop
          (𝓝 (1 / (D.d : ℝ))) := by
        have hr : Tendsto (fun k : ℕ ↦ (1 : ℝ) + (1 : ℝ) / (k : ℝ)) atTop (𝓝 1) := by
          simpa [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
            ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
        refine (hr.div_const (D.d : ℝ)).congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hd0 : (D.d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr D.hd_pos.ne'
        push_cast; field_simp [hk0, hd0]
      have hprod : Tendsto (fun k : ℕ ↦ (|t| * (D.d : ℝ) * Mφ) / ((k * D.d : ℕ) : ℝ) +
          (((k + 1 : ℕ) : ℝ) / ((k : ℝ) * (D.d : ℝ))) *
            (Real.log (sftPartitionSum D.TBlock (t • D.blockPotential φ) (k + 1)) /
              ((k + 1 : ℕ) : ℝ))) atTop
          (𝓝 ((1 / (D.d : ℝ)) * sftTopologicalPressure D.TBlock (t • D.blockPotential φ))) := by
        simpa [zero_add] using h1.add (hratio.mul h2)
      refine hprod.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hk10 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hd0 : (D.d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr D.hd_pos.ne'
      dsimp only; simp only [Nat.cast_mul]; field_simp [hk0, hk10, hd0]
    refine le_of_tendsto_of_tendsto
      ((tendsto_log_sftPartitionSum_div (abs_smul_le hMφ t)).comp hmul_top) hlimR
      (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
    have hZ : sftPartitionSum T (t • φ) (k * D.d) ≤
        Real.exp (|t| * (D.d : ℝ) * Mφ) *
          sftPartitionSum D.TBlock (t • D.blockPotential φ) (k + 1) := by
      rw [sftPartitionSum_def]
      refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨x, rfl⟩
      obtain ⟨y, hflat_y⟩ := D.exists_unflatten_shift x
      refine (D.transferOp_le_mul_shift hMφ t hk x).trans
        (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
      rw [← hflat_y, ← D.transferOp_block_eq φ t (k + 1) y, sftPartitionSum_def]
      exact le_csSup (bddAbove_sftTransferOp_iterate_one
        (fun z ↦ (le_abs_self _).trans (abs_smul_le hMΦ t z)) (k + 1)) ⟨y, rfl⟩
    have hlog := Real.log_le_log (sftPartitionSum_pos (abs_smul_le hMφ t) (k * D.d)) hZ
    rw [Real.log_mul (Real.exp_pos _).ne'
      (sftPartitionSum_pos (abs_smul_le hMΦ t) (k + 1)).ne', Real.log_exp] at hlog
    exact div_le_div_of_nonneg_right hlog (Nat.cast_nonneg _)
  exact le_antisymm hhi hlo

end CyclicBlockData

/-- Frobenius cyclic-class block shift reduction: every irreducible SFT satisfies the
zero-temperature pressure dichotomy via reduction to a primitive block SFT. -/
theorem sftTopologicalPressure_dichotomy_of_isIrreducible {ι : Type*} [Fintype ι]
    {T : ι → ι → Prop} (hirr : (Matrix.transitionMatrix ℝ T).IsIrreducible)
    [Nonempty (OneSidedMarkovSpace T)] {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {φ : OneSidedMarkovSpace T → ℝ} (hφ : IsOneSidedHolder ρ φ) :
    HasZeroTempDichotomy (fun t : ℝ ↦ sftTopologicalPressure T (t • φ)) := by
  classical
  let D := CyclicBlockData.ofIrreducible hirr
  have : Nonempty D.Block := ⟨(D.exists_unflatten_shift (Classical.arbitrary _)).choose.val 0⟩
  have hTBlock_prim := D.isPrimitive_TBlock
  have : Nonempty (OneSidedMarkovSpace D.TBlock) :=
    nonempty_oneSidedMarkovSpace_of_isPrimitive hTBlock_prim
  have hΦ_holder := D.isOneSidedHolder_blockPotential hρ0 hφ
  obtain ⟨h₀, hlo, hlim, hdich⟩ :=
    sftTopologicalPressure_dichotomy_of_isPrimitive hTBlock_prim hρ0 hρ1 hΦ_holder
  have hG : HasZeroTempDichotomy
      (fun t : ℝ ↦ sftTopologicalPressure D.TBlock (t • D.blockPotential φ)) :=
    ⟨maxErgodicAverage D.TBlock (D.blockPotential φ), h₀, hlo, hlim,
      hdich.imp (fun h ↦ Eventually.of_forall h)
        (fun ⟨c, hc, α, hα, hg⟩ ↦ ⟨c, hc, α, hα, eventually_atTop.mpr ⟨0, fun t ht ↦ hg t ht⟩⟩)⟩
  exact hG.scale (Nat.cast_pos.mpr D.hd_pos) (D.pressure_eq hρ0 hφ)

end IrreducibleReduction

end Dynamics
