/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Convex.Sequence.Asymptotic
public import TauCeti.NumberTheory.NewtonPolygon.Mul

import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.PowerSeries.Order

/-!
# Hoffmann's Slope-Width Function for Newton Polygons of Power Series

For a formal power series $f = \sum_{i=0}^\infty a_i X^i \in K\llbracket X \rrbracket$ over a
ring $K$ equipped with an additive valuation $v : K \to \mathbb{R} \cup \{\infty\}$, Hoffmann's
slope-length function $f^* : \overline{\mathbb{R}} \to \overline{\mathbb{N}}$ records the
horizontal projection length of the face of the Newton polygon $\mathrm{NP}(f)$ of slope $s$:
* for $s \in \mathbb{R}$, $f^*(s)$ is the width $u - l$ when $\mathrm{NP}(f)$ has a finite face
  $[l, u]$ of slope $s$, $\infty$ when $\mathrm{NP}(f)$ has an infinite supporting face of slope
  $s$, and $0$ otherwise;
* $f^*(-\infty) = \infty$ when $f \neq 0$ and the coefficient heights $n \mapsto v(a_n)$ admit no
  real affine minorant (vertical Newton polygon), and $0$ otherwise;
* $f^*(\infty) = \infty$ when $f \neq 0$ has finite coefficient support (a polynomial), and $0$
  otherwise.

The supremum of active slopes is $S(f) = \sup \{s \in \overline{\mathbb{R}} \mid f^*(s) \neq 0\}$.
When $v$ is faithful ($v(x) = \infty \implies x = 0$), this module develops the characterizations of
$f^*$ and $S(f)$ in terms of supporting faces, unit slopes, and linear growth of valuations.

## Main definitions

* `PowerSeries.hoffmannSlopeWidth`: the horizontal projection length `f*(s) : ℕ∞` at slope
  `s : EReal`.
* `PowerSeries.hoffmannMaxSlope`: the supremum active slope `S(f) : EReal`.

## Main results

* `PowerSeries.hoffmannSlopeWidth_coe_eq_of_isFiniteFace`: on a finite face `[l, u]`,
  `f*(r) = u - l`.
* `PowerSeries.hoffmannSlopeWidth_coe_ne_zero_iff`: `f*(r) ≠ 0` iff `r` is a unit slope of
  `NP(f)`.
* `PowerSeries.hoffmannMaxSlope_eq_linearGrowthInf`: for admissible non-polynomial series,
  `S(f) = linearGrowthInf (fun n ↦ (v (coeff n f)).toEReal)`.
* `PowerSeries.exists_isFiniteFace_of_coe_lt_hoffmannMaxSlope`: every real slope `r < S(f)`
  cuts out a finite face on `NP(f)`.
* `PowerSeries.zero_le_hoffmannMaxSlope_of_nonneg`: for nonzero `f` with nonnegative valuations
  `0 ≤ v (coeff n f)`, we have `0 ≤ S(f)`.

## References

* D. W. Hoffmann, *The Newton polygon of a product of power series*, Manuscripta Math. 85 (1994),
  109–118, §1.
* Rishu Garg, Jitender Singh, *Some factorization results for formal power series*,
  arXiv:2501.05375 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter LinearGrowth Set TauCeti
open scoped PowerSeries

namespace PowerSeries

section Definitions

variable {K : Type*} [Ring K]

/-- Hoffmann's slope-length function `f*(s) : ℕ∞` for `f : K⟦X⟧`, additive valuation
`v : AddValuation K (WithTop ℝ)`, and extended real slope `s : EReal`. -/
noncomputable def hoffmannSlopeWidth (f : K⟦X⟧) (v : AddValuation K (WithTop ℝ))
    (s : EReal) : ℕ∞ := by
  classical
  exact
    if f = 0 then 0
    else if s = ⊥ then if IsAdmissible (fun n ↦ v (coeff n f)) then 0 else ⊤
    else if s = ⊤ then if {n : ℕ | coeff n f ≠ 0}.Finite then ⊤ else 0
    else
      let r : ℝ := s.toReal
      let h := f.newtonPolygon v
      if IsAdmissible (fun n ↦ v (coeff n f)) then
        let sv := supportingValue h r
        if sv = ⊥ ∨ sv = ⊤ then 0
        else
          let F := supportingFace h r sv.toReal
          if hF : F.Nonempty then
            if hFfin : F.Finite then
              ((hFfin.toFinset.max' (hFfin.toFinset_nonempty.mpr hF) -
                hFfin.toFinset.min' (hFfin.toFinset_nonempty.mpr hF) : ℕ) : ℕ∞)
            else ⊤
          else 0
      else 0

/-- The supremum active slope `S(f) = sup {s ∈ ℝ̄ | f*(s) ≠ 0}` of a formal power series. -/
noncomputable def hoffmannMaxSlope (f : K⟦X⟧) (v : AddValuation K (WithTop ℝ)) : EReal :=
  sSup {s : EReal | f.hoffmannSlopeWidth v s ≠ 0}

/-- Definitional unfolding of `PowerSeries.hoffmannMaxSlope`. -/
theorem hoffmannMaxSlope_def (f : K⟦X⟧) (v : AddValuation K (WithTop ℝ)) :
    f.hoffmannMaxSlope v = sSup {s : EReal | f.hoffmannSlopeWidth v s ≠ 0} := by
  rw [hoffmannMaxSlope]

/-- The slope width of the zero series is `0` at every slope. -/
@[simp]
theorem hoffmannSlopeWidth_zero (v : AddValuation K (WithTop ℝ)) (s : EReal) :
    (0 : K⟦X⟧).hoffmannSlopeWidth v s = 0 := by
  classical
  rw [hoffmannSlopeWidth, ite_eq_left rfl]

/-- The supremum active slope of the zero series is `⊥`. -/
@[simp]
theorem hoffmannMaxSlope_zero (v : AddValuation K (WithTop ℝ)) :
    (0 : K⟦X⟧).hoffmannMaxSlope v = ⊥ := by
  simp [hoffmannMaxSlope_def]

end Definitions

section BasicAPI

variable {K : Type*} [Ring K] {f : K⟦X⟧} {v : AddValuation K (WithTop ℝ)}

private theorem eq_zero_iff_eq_top (hv : ∀ x : K, v x = ⊤ → x = 0) {x : K} :
    v x = ⊤ ↔ x = 0 :=
  ⟨hv x, fun hx ↦ hx ▸ v.map_zero⟩

private theorem setOf_coeff_ne_zero_eq (hv : ∀ x : K, v x = ⊤ → x = 0) (h : K⟦X⟧) :
    {n : ℕ | coeff n h ≠ 0} = {n : ℕ | v (coeff n h) ≠ ⊤} := by
  ext n
  simp [eq_zero_iff_eq_top hv]

private theorem exists_addVal_coeff_ne_top (hv : ∀ x : K, v x = ⊤ → x = 0) (hf0 : f ≠ 0) :
    ∃ n : ℕ, v (coeff n f) ≠ ⊤ := by
  have hne : ∃ n : ℕ, coeff n f ≠ 0 := by
    by_contra h
    push Not at h
    exact hf0 (PowerSeries.ext h)
  obtain ⟨n, hn⟩ := hne
  exact ⟨n, fun ht ↦ hn (hv _ ht)⟩

/-- At `⊥` (`-∞`), an admissible series has slope width `0`. -/
theorem hoffmannSlopeWidth_bot_eq_zero_of_isAdmissible
    (ha : IsAdmissible (fun n ↦ v (coeff n f))) :
    f.hoffmannSlopeWidth v ⊥ = 0 := by
  classical
  by_cases hf0 : f = 0
  · subst hf0; simp
  rw [hoffmannSlopeWidth, ite_eq_right hf0, ite_eq_left rfl, ite_eq_left ha]

/-- At `⊥` (`-∞`), a nonzero inadmissible series has slope width `⊤`. -/
theorem hoffmannSlopeWidth_bot_eq_top_of_not_isAdmissible (hf0 : f ≠ 0)
    (ha : ¬ IsAdmissible (fun n ↦ v (coeff n f))) :
    f.hoffmannSlopeWidth v ⊥ = ⊤ := by
  classical
  rw [hoffmannSlopeWidth, ite_eq_right hf0, ite_eq_left rfl, ite_eq_right ha]

/-- At `⊤` (`+∞`), a nonzero polynomial has slope width `⊤`. -/
theorem hoffmannSlopeWidth_top_eq_top_of_finite (hf0 : f ≠ 0)
    (hfin : {n : ℕ | coeff n f ≠ 0}.Finite) :
    f.hoffmannSlopeWidth v ⊤ = ⊤ := by
  classical
  rw [hoffmannSlopeWidth, ite_eq_right hf0, ite_eq_right top_ne_bot, ite_eq_left rfl,
    ite_eq_left hfin]

/-- At `⊤` (`+∞`), a series with infinitely many nonzero coefficients has slope width `0`. -/
theorem hoffmannSlopeWidth_top_eq_zero_of_infinite
    (hinf : {n : ℕ | coeff n f ≠ 0}.Infinite) :
    f.hoffmannSlopeWidth v ⊤ = 0 := by
  classical
  by_cases hf0 : f = 0
  · subst hf0; simp
  rw [hoffmannSlopeWidth, ite_eq_right hf0, ite_eq_right top_ne_bot, ite_eq_left rfl,
    ite_eq_right hinf]

/-- At any real slope, an inadmissible series has slope width `0`. -/
theorem hoffmannSlopeWidth_coe_eq_zero_of_not_isAdmissible
    (ha : ¬ IsAdmissible (fun n ↦ v (coeff n f))) (r : ℝ) :
    f.hoffmannSlopeWidth v r = 0 := by
  classical
  by_cases hf0 : f = 0
  · subst hf0; simp
  rw [hoffmannSlopeWidth, ite_eq_right hf0, ite_eq_right (EReal.coe_ne_bot r),
    ite_eq_right (EReal.coe_ne_top r), ite_eq_right ha]

private theorem hoffmannSlopeWidth_coe_eq (hf0 : f ≠ 0)
    (ha : IsAdmissible (fun n ↦ v (coeff n f))) (r : ℝ) :
    f.hoffmannSlopeWidth v r = by
      classical
      exact
        let h := f.newtonPolygon v
        let sv := supportingValue h r
        if sv = ⊥ ∨ sv = ⊤ then 0
        else
          let F := supportingFace h r sv.toReal
          if hF : F.Nonempty then
            if hFfin : F.Finite then
              ((hFfin.toFinset.max' (hFfin.toFinset_nonempty.mpr hF) -
                hFfin.toFinset.min' (hFfin.toFinset_nonempty.mpr hF) : ℕ) : ℕ∞)
            else ⊤
          else 0 := by
  classical
  rw [hoffmannSlopeWidth, ite_eq_right hf0, ite_eq_right (EReal.coe_ne_bot r),
    ite_eq_right (EReal.coe_ne_top r), ite_eq_left ha]
  dsimp only
  rfl

/-- On a finite face `[l, u]` of slope `r`, `hoffmannSlopeWidth f v r` equals `u - l`. -/
theorem hoffmannSlopeWidth_coe_eq_of_isFiniteFace {r : ℝ} {l u : ℕ}
    (hf0 : f ≠ 0) (ha : IsAdmissible (fun n ↦ v (coeff n f)))
    (hface : IsFiniteFace (f.newtonPolygon v) r l u) :
    f.hoffmannSlopeWidth v r = ((u - l : ℕ) : ℕ∞) := by
  classical
  obtain ⟨c, hc⟩ := hface.existsUnique_supportingValue_eq
  obtain ⟨d, hd, hdF⟩ := hface.exists_intercept
  have hlc : l ∈ supportingFace (f.newtonPolygon v) r d :=
    hdF.symm.subset ⟨le_rfl, hface.left_le_right⟩
  have hcd : c = d := EReal.coe_injective
    (hc.1.symm.trans (supportingValue_eq_coe_of_mem_supportingFace hd hlc))
  subst hcd
  have hFne : (supportingFace (f.newtonPolygon v) r c).Nonempty :=
    ⟨l, hdF.symm.subset ⟨le_rfl, hface.left_le_right⟩⟩
  have hFfin : (supportingFace (f.newtonPolygon v) r c).Finite :=
    hdF ▸ Set.finite_Icc l u
  have hmin : hFfin.toFinset.min' (hFfin.toFinset_nonempty.mpr hFne) = l := by
    apply le_antisymm
    · exact Finset.min'_le _ _
        (hFfin.mem_toFinset.mpr (hdF.symm.subset ⟨le_rfl, hface.left_le_right⟩))
    · refine Finset.le_min' _ _ _ fun n hn ↦ ?_
      exact (Set.mem_Icc.mp (hdF ▸ hFfin.mem_toFinset.mp hn)).1
  have hmax : hFfin.toFinset.max' (hFfin.toFinset_nonempty.mpr hFne) = u := by
    apply le_antisymm
    · refine Finset.max'_le _ _ _ fun n hn ↦ ?_
      exact (Set.mem_Icc.mp (hdF ▸ hFfin.mem_toFinset.mp hn)).2
    · exact Finset.le_max' _ _
        (hFfin.mem_toFinset.mpr (hdF.symm.subset ⟨hface.left_le_right, le_rfl⟩))
  rw [hoffmannSlopeWidth_coe_eq hf0 ha r]
  dsimp only
  rw [hc.1]
  have hne : ¬ ((c : EReal) = ⊥ ∨ (c : EReal) = ⊤) := by
    simp [EReal.coe_ne_bot, EReal.coe_ne_top]
  rw [ite_eq_right hne, EReal.toReal_coe, dite_eq_left hFne, dite_eq_left hFfin, hmin, hmax]

/-- If `NP(f)` has an infinite supporting face at slope `r`, `hoffmannSlopeWidth f v r = ⊤`. -/
theorem hoffmannSlopeWidth_coe_eq_top_of_infinite {r c : ℝ} (hf0 : f ≠ 0)
    (ha : IsAdmissible (fun n ↦ v (coeff n f)))
    (hc : IsSupportingLine (f.newtonPolygon v) r c)
    (hinf : (supportingFace (f.newtonPolygon v) r c).Infinite) :
    f.hoffmannSlopeWidth v r = ⊤ := by
  classical
  obtain ⟨n, hn⟩ := hinf.nonempty
  have hsv : supportingValue (f.newtonPolygon v) r = (c : EReal) :=
    supportingValue_eq_coe_of_mem_supportingFace hc hn
  rw [hoffmannSlopeWidth_coe_eq hf0 ha r]
  dsimp only
  rw [hsv]
  have hne : ¬ ((c : EReal) = ⊥ ∨ (c : EReal) = ⊤) := by
    simp [EReal.coe_ne_bot, EReal.coe_ne_top]
  rw [ite_eq_right hne, EReal.toReal_coe, dite_eq_left hinf.nonempty, dite_eq_right hinf]

/-- An infinite supporting face of `NP(f)` gives `hoffmannSlopeWidth f v r = ⊤`, and
conversely `hoffmannSlopeWidth f v r = ⊤` for a real slope implies an infinite supporting face. -/
theorem hoffmannSlopeWidth_coe_eq_top_iff (hf0 : f ≠ 0)
    (ha : IsAdmissible (fun n ↦ v (coeff n f))) (r : ℝ) :
    f.hoffmannSlopeWidth v r = ⊤ ↔
      ∃ c : ℝ, IsSupportingLine (f.newtonPolygon v) r c ∧
        (supportingFace (f.newtonPolygon v) r c).Infinite := by
  classical
  constructor
  · intro htop
    rw [hoffmannSlopeWidth_coe_eq hf0 ha r] at htop
    dsimp only at htop
    split_ifs at htop with hsv hFne hFfin
    · simp at htop
    · exact absurd htop (WithTop.coe_ne_top)
    · have hnbot : supportingValue (f.newtonPolygon v) r ≠ ⊥ := fun h ↦ hsv (Or.inl h)
      have hntop : supportingValue (f.newtonPolygon v) r ≠ ⊤ := fun h ↦ hsv (Or.inr h)
      have hcoe : ((supportingValue (f.newtonPolygon v) r).toReal : EReal) =
          supportingValue (f.newtonPolygon v) r :=
        EReal.coe_toReal hntop hnbot
      refine ⟨(supportingValue (f.newtonPolygon v) r).toReal,
        isSupportingLine_iff.mpr hcoe.le, hFfin⟩
    · simp at htop
  · rintro ⟨c, hc, hinf⟩
    exact hoffmannSlopeWidth_coe_eq_top_of_infinite hf0 ha hc hinf

/-- A real slope `r` has nonzero width on an admissible nonzero power series iff `r` is the slope
of at least one finite unit edge of its Newton polygon. -/
theorem hoffmannSlopeWidth_coe_ne_zero_iff (hf0 : f ≠ 0)
    (ha : IsAdmissible (fun n ↦ v (coeff n f))) (r : ℝ) :
    f.hoffmannSlopeWidth v r ≠ 0 ↔
      ∃ i ∈ finiteEdges (f.newtonPolygon v), unitSlope (f.newtonPolygon v) i = r := by
  classical
  have hcv : IsConvexSeq (f.newtonPolygon v) := isConvexSeq_newtonPolygon f v
  constructor
  · intro hne
    rw [hoffmannSlopeWidth_coe_eq hf0 ha r] at hne
    dsimp only at hne
    split_ifs at hne with hsv hFne hFfin
    · exact (hne rfl).elim
    · set c := (supportingValue (f.newtonPolygon v) r).toReal
      have hnbot : supportingValue (f.newtonPolygon v) r ≠ ⊥ := fun h ↦ hsv (Or.inl h)
      have hntop : supportingValue (f.newtonPolygon v) r ≠ ⊤ := fun h ↦ hsv (Or.inr h)
      have hcoe : (c : EReal) = supportingValue (f.newtonPolygon v) r :=
        EReal.coe_toReal hntop hnbot
      have hc : IsSupportingLine (f.newtonPolygon v) r c := isSupportingLine_iff.mpr hcoe.le
      obtain ⟨l, u, hface⟩ := hcv.exists_isFiniteFace_of_finite_supportingFace hc hFfin hFne
      have hlu : l < u := by
        by_contra hle
        have heq : u = l := le_antisymm (not_lt.mp hle) hface.left_le_right
        have hw : f.hoffmannSlopeWidth v r = 0 := by
          rw [hoffmannSlopeWidth_coe_eq_of_isFiniteFace hf0 ha hface, heq, Nat.sub_self,
            Nat.cast_zero]
        rw [hoffmannSlopeWidth_coe_eq hf0 ha r] at hw
        dsimp only at hw
        rw [ite_eq_right hsv, dite_eq_left hFne, dite_eq_left hFfin] at hw
        exact hne hw
      refine ⟨l, mem_finiteEdges.mpr ⟨hface.left_ne_top, ?_⟩, hface.unitSlope_eq le_rfl hlu⟩
      exact hcv.ne_top_of_le_of_le hface.left_ne_top hface.right_ne_top
        (Nat.le_succ l) hlu
    · set c := (supportingValue (f.newtonPolygon v) r).toReal
      have hnbot : supportingValue (f.newtonPolygon v) r ≠ ⊥ := fun h ↦ hsv (Or.inl h)
      have hntop : supportingValue (f.newtonPolygon v) r ≠ ⊤ := fun h ↦ hsv (Or.inr h)
      have hc : IsSupportingLine (f.newtonPolygon v) r c :=
        isSupportingLine_iff.mpr (EReal.coe_toReal hntop hnbot).le
      have hinf : (supportingFace (f.newtonPolygon v) r c).Infinite := hFfin
      obtain ⟨i, hi⟩ := hinf.nonempty
      obtain ⟨k, hk, hik⟩ := not_bddAbove_iff.mp hinf.not_bddAbove i
      have hi1 : i + 1 ∈ supportingFace (f.newtonPolygon v) r c :=
        (hcv.ordConnected_supportingFace hc).out hi hk ⟨Nat.le_succ i, hik⟩
      have hit : f.newtonPolygon v i ≠ ⊤ := by
        rw [mem_supportingFace.mp hi]
        exact WithTop.coe_ne_top
      have hi1t : f.newtonPolygon v (i + 1) ≠ ⊤ := by
        rw [mem_supportingFace.mp hi1]
        exact WithTop.coe_ne_top
      refine ⟨i, mem_finiteEdges.mpr ⟨hit, hi1t⟩, ?_⟩
      rw [unitSlope_def, mem_supportingFace.mp hi, mem_supportingFace.mp hi1,
        WithTop.untop₀_coe, WithTop.untop₀_coe]
      push_cast
      ring
    · exact (hne rfl).elim
  · rintro ⟨i, hi, rfl⟩
    have hif := mem_finiteEdges.mp hi
    set r := unitSlope (f.newtonPolygon v) i
    set c := (f.newtonPolygon v i).untop₀ - r * i
    have hc : IsSupportingLine (f.newtonPolygon v) r c := by
      refine (hcv.isSupportingLine_iff_unitSlope hif.1 r).mpr ⟨fun j hj hjf ↦ ?_, fun _ ↦ le_rfl⟩
      exact hcv.monotoneOn (mem_finiteEdges.mpr ⟨hjf, hj ▸ hif.1⟩) hi (by omega)
    have him : i ∈ supportingFace (f.newtonPolygon v) r c := by
      rw [mem_supportingFace, ← WithTop.coe_untop₀_of_ne_top hif.1, WithTop.coe_eq_coe]
      dsimp [c]
      ring
    have hi1m : i + 1 ∈ supportingFace (f.newtonPolygon v) r c := by
      rw [mem_supportingFace, ← WithTop.coe_untop₀_of_ne_top hif.2, WithTop.coe_eq_coe]
      have hus : (f.newtonPolygon v (i + 1)).untop₀ - (f.newtonPolygon v i).untop₀ = r := by
        rw [← unitSlope_def]
      dsimp [c]
      push_cast
      linarith
    have hsv : supportingValue (f.newtonPolygon v) r = (c : EReal) :=
      supportingValue_eq_coe_of_mem_supportingFace hc him
    rw [hoffmannSlopeWidth_coe_eq hf0 ha r]
    dsimp only
    rw [hsv]
    have hne : ¬ ((c : EReal) = ⊥ ∨ (c : EReal) = ⊤) := by
      simp [EReal.coe_ne_bot, EReal.coe_ne_top]
    rw [ite_eq_right hne, EReal.toReal_coe, dite_eq_left ⟨i, him⟩]
    split_ifs with hfin
    · have hmin : hfin.toFinset.min' (hfin.toFinset_nonempty.mpr ⟨i, him⟩) ≤ i :=
        Finset.min'_le _ _ (hfin.mem_toFinset.mpr him)
      have hmax : i + 1 ≤ hfin.toFinset.max' (hfin.toFinset_nonempty.mpr ⟨i, him⟩) :=
        Finset.le_max' _ _ (hfin.mem_toFinset.mpr hi1m)
      intro h0
      have hsub :
          hfin.toFinset.max' (hfin.toFinset_nonempty.mpr ⟨i, him⟩) -
            hfin.toFinset.min' (hfin.toFinset_nonempty.mpr ⟨i, him⟩) = 0 := by
        exact_mod_cast h0
      omega
    · exact ENat.top_ne_zero

/-- For a nonzero inadmissible power series, `S(f) = ⊥`. -/
theorem hoffmannMaxSlope_eq_bot_of_not_isAdmissible (hf0 : f ≠ 0)
    (ha : ¬ IsAdmissible (fun n ↦ v (coeff n f))) :
    f.hoffmannMaxSlope v = ⊥ := by
  rw [hoffmannMaxSlope_def]
  have hset : {s : EReal | f.hoffmannSlopeWidth v s ≠ 0} = {⊥} := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hs
      rcases s with _ | _ | r
      · rfl
      · exfalso
        have hinf : {n : ℕ | coeff n f ≠ 0}.Infinite := by
          intro hfin
          have hfin_v : {n : ℕ | v (coeff n f) ≠ ⊤}.Finite :=
            hfin.subset fun n hn h0 ↦ hn (by rw [h0, v.map_zero])
          exact ha (isAdmissible_iff_exists_supportingValue_ne_bot.mpr
            ⟨0, supportingValue_ne_bot_of_finite hfin_v 0⟩)
        exact hs (hoffmannSlopeWidth_top_eq_zero_of_infinite hinf)
      · exact (hs (hoffmannSlopeWidth_coe_eq_zero_of_not_isAdmissible ha r)).elim
    · rintro rfl
      rw [hoffmannSlopeWidth_bot_eq_top_of_not_isAdmissible hf0 ha]
      exact ENat.top_ne_zero
  rw [hset, csSup_singleton]

/-- For a nonzero polynomial, `S(f) = ⊤`. -/
theorem hoffmannMaxSlope_eq_top_of_finite_support (hf0 : f ≠ 0)
    (hfin : {n : ℕ | coeff n f ≠ 0}.Finite) :
    f.hoffmannMaxSlope v = ⊤ := by
  rw [hoffmannMaxSlope_def]
  refine top_le_iff.mp (le_sSup ?_)
  rw [Set.mem_ofPred_eq, hoffmannSlopeWidth_top_eq_top_of_finite hf0 hfin]
  exact ENat.top_ne_zero

/-- A nonzero admissible series with infinitely many nonzero coefficients has infinitely many
finite edges in its Newton polygon. -/
theorem infinite_finiteEdges_of_infinite_support (hv : ∀ x : K, v x = ⊤ → x = 0)
    (ha : IsAdmissible (fun n ↦ v (coeff n f)))
    (hinf : {n : ℕ | coeff n f ≠ 0}.Infinite) :
    (finiteEdges (f.newtonPolygon v)).Infinite := by
  have hinf' : {n : ℕ | v (coeff n f) ≠ ⊤}.Infinite := by
    rwa [← setOf_coeff_ne_zero_eq hv f]
  have hpoly : {n : ℕ | f.newtonPolygon v n ≠ ⊤}.Infinite :=
    hinf'.mono fun n hn ↦ ne_top_of_le_ne_top hn (newtonPolygon_le ha n)
  obtain ⟨d, hd⟩ := InfiniteSlopeData.exists_heights_eq_iff.mpr
    ⟨isConvexSeq_newtonPolygon f v, hpoly⟩
  rw [← hd]
  refine (Set.Ici_infinite d.start).mono fun n hn ↦ ?_
  exact mem_finiteEdges.mpr ⟨d.heights_ne_top_iff.mpr hn,
    d.heights_ne_top_iff.mpr (hn.trans (Nat.le_succ n))⟩

/-- `⊥ < S(f)` iff `f ≠ 0` and its coefficient heights are admissible. -/
theorem bot_lt_hoffmannMaxSlope_iff (hv : ∀ x : K, v x = ⊤ → x = 0) :
    ⊥ < f.hoffmannMaxSlope v ↔ f ≠ 0 ∧ IsAdmissible (fun n ↦ v (coeff n f)) := by
  constructor
  · intro hlt
    have hf0 : f ≠ 0 := by
      rintro rfl
      simp at hlt
    refine ⟨hf0, ?_⟩
    by_contra ha
    rw [hoffmannMaxSlope_eq_bot_of_not_isAdmissible hf0 ha] at hlt
    exact (lt_irrefl _) hlt
  · rintro ⟨hf0, ha⟩
    by_cases hfin : {n : ℕ | coeff n f ≠ 0}.Finite
    · rw [hoffmannMaxSlope_eq_top_of_finite_support hf0 hfin]
      exact bot_lt_top
    · have hinf : {n : ℕ | coeff n f ≠ 0}.Infinite := hfin
      obtain ⟨i, hi⟩ := (infinite_finiteEdges_of_infinite_support hv ha hinf).nonempty
      have hw : f.hoffmannSlopeWidth v (unitSlope (f.newtonPolygon v) i) ≠ 0 :=
        (hoffmannSlopeWidth_coe_ne_zero_iff hf0 ha _).mpr ⟨i, hi, rfl⟩
      exact (EReal.bot_lt_coe _).trans_le (hoffmannMaxSlope_def f v ▸ le_sSup hw)

/-- For a nonzero admissible series with infinite support, `S(f)` equals the supremum of the
finite unit slopes of `NP(f)`. -/
theorem hoffmannMaxSlope_eq_iSup_unitSlope
    (hf0 : f ≠ 0) (ha : IsAdmissible (fun n ↦ v (coeff n f)))
    (hinf : {n : ℕ | coeff n f ≠ 0}.Infinite) :
    f.hoffmannMaxSlope v =
      ⨆ i : finiteEdges (f.newtonPolygon v), (unitSlope (f.newtonPolygon v) i : EReal) := by
  rw [hoffmannMaxSlope_def]
  refine le_antisymm (sSup_le fun s hs ↦ ?_) (iSup_le fun i ↦ le_sSup ?_)
  · rcases s with _ | _ | r
    · exact bot_le
    · exact (hs (hoffmannSlopeWidth_top_eq_zero_of_infinite hinf)).elim
    · obtain ⟨i, hi, rfl⟩ := (hoffmannSlopeWidth_coe_ne_zero_iff hf0 ha r).mp hs
      exact le_iSup (fun j : finiteEdges (f.newtonPolygon v) ↦
        (unitSlope (f.newtonPolygon v) j : EReal)) ⟨i, hi⟩
  · exact (hoffmannSlopeWidth_coe_ne_zero_iff hf0 ha _).mpr ⟨i.val, i.property, rfl⟩

/-- For a nonzero admissible series with infinite support, `S(f)` equals the lower linear
growth of its coefficient valuations. -/
theorem hoffmannMaxSlope_eq_linearGrowthInf (hv : ∀ x : K, v x = ⊤ → x = 0)
    (hf0 : f ≠ 0) (ha : IsAdmissible (fun n ↦ v (coeff n f)))
    (hinf : {n : ℕ | coeff n f ≠ 0}.Infinite) :
    f.hoffmannMaxSlope v = linearGrowthInf (fun n ↦ (v (coeff n f)).toEReal) := by
  have hinf' : {n : ℕ | v (coeff n f) ≠ ⊤}.Infinite := by
    rwa [← setOf_coeff_ne_zero_eq hv f]
  rw [hoffmannMaxSlope_eq_iSup_unitSlope hf0 ha hinf, newtonPolygon_def]
  exact (linearGrowthInf_eq_iSup_unitSlope_lowerConvexEnvelope ha hinf').symm

/-- Any real slope strictly below `S(f)` cuts out a finite face on `NP(f)`. -/
theorem exists_isFiniteFace_of_coe_lt_hoffmannMaxSlope (hv : ∀ x : K, v x = ⊤ → x = 0)
    (hf0 : f ≠ 0) {r : ℝ} (hr : (r : EReal) < f.hoffmannMaxSlope v) :
    ∃ l u : ℕ, IsFiniteFace (f.newtonPolygon v) r l u := by
  have ha : IsAdmissible (fun n ↦ v (coeff n f)) :=
    ((bot_lt_hoffmannMaxSlope_iff hv).mp ((EReal.bot_lt_coe r).trans hr)).2
  have hcv := isConvexSeq_newtonPolygon f v
  by_cases hfin : {n : ℕ | coeff n f ≠ 0}.Finite
  · have hfin_a : {n : ℕ | v (coeff n f) ≠ ⊤}.Finite := by
      rwa [← setOf_coeff_ne_zero_eq hv f]
    have hfin_np : {n : ℕ | f.newtonPolygon v n ≠ ⊤}.Finite := by
      obtain ⟨m, hm⟩ := hfin_a.bddAbove
      refine (Set.finite_Iic m).subset fun n hn ↦ ?_
      dsimp only [Set.mem_ofPred_eq] at hn
      rw [newtonPolygon_def, lowerConvexEnvelope_ne_top_iff ha] at hn
      obtain ⟨_, _, k, hnk, _, hk⟩ := hn
      exact hnk.trans (hm hk)
    obtain ⟨n₀, hn₀⟩ := exists_addVal_coeff_ne_top hv hf0
    have hne_np : {n : ℕ | f.newtonPolygon v n ≠ ⊤}.Nonempty :=
      ⟨n₀, ne_top_of_le_ne_top hn₀ (newtonPolygon_le ha n₀)⟩
    exact hcv.exists_isFiniteFace_of_finiteDomain hfin_np hne_np r
  · have hinf : {n : ℕ | coeff n f ≠ 0}.Infinite := hfin
    rw [hoffmannMaxSlope_eq_iSup_unitSlope hf0 ha hinf] at hr
    obtain ⟨i, hi⟩ := lt_iSup_iff.mp hr
    obtain ⟨l, u, hface, _⟩ :=
      hcv.exists_isFiniteFace_of_lt_unitSlope i.property (EReal.coe_lt_coe_iff.mp hi)
    exact ⟨l, u, hface⟩

/-- For a nonzero formal power series whose coefficients all have nonnegative valuation
`0 ≤ v (coeff n f)`, the supremum active slope satisfies `0 ≤ S(f)`. -/
theorem zero_le_hoffmannMaxSlope_of_nonneg (hv : ∀ x : K, v x = ⊤ → x = 0)
    (hf0 : f ≠ 0) (hnn : ∀ n : ℕ, 0 ≤ v (coeff n f)) :
    0 ≤ f.hoffmannMaxSlope v := by
  have ha : IsAdmissible (fun n ↦ v (coeff n f)) :=
    isAdmissible_iff.mpr ⟨0, 0, fun n ↦ by simpa using hnn n⟩
  by_cases hfin : {n : ℕ | coeff n f ≠ 0}.Finite
  · rw [hoffmannMaxSlope_eq_top_of_finite_support hf0 hfin]
    exact le_top
  · have hinf : {n : ℕ | coeff n f ≠ 0}.Infinite := hfin
    rw [hoffmannMaxSlope_eq_linearGrowthInf hv hf0 ha hinf]
    exact EReal.coe_zero ▸ le_linearGrowthInf_of_affine_le (c := 0) (σ := 0) fun n ↦ by
      simpa using hnn n

/-- A nonzero constant series has `S(C c) = ⊤`. -/
theorem hoffmannMaxSlope_C {c : K} (hc : c ≠ 0) :
    (C c).hoffmannMaxSlope v = ⊤ := by
  refine hoffmannMaxSlope_eq_top_of_finite_support
    (fun h ↦ hc (by simpa using congrArg (coeff 0) h)) ?_
  refine (Set.finite_singleton 0).subset fun n hn ↦ ?_
  rw [Set.mem_ofPred_eq, coeff_C] at hn
  split_ifs at hn with h0
  · exact Set.mem_singleton_iff.mpr h0
  · exact (hn rfl).elim

end BasicAPI

end PowerSeries
