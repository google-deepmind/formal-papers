/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import PaperLib.AlgebraicTopology.PersistentHomology.OneDimSublevel.LocalMinPairing
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Circle Sublevel Persistence Diagrams for Periodic Functions

This module constructs the zero-dimensional sublevel persistence diagram
`AlgebraicTopology.circleSublevelDiagram` of a continuous $1$-periodic function
$f : \mathbb{R} \to \mathbb{R}$ by cutting the circle $S^1 = \mathbb{R}/\mathbb{Z}$ at a
global maximizer $x_*$ and taking the closed-interval diagram `sublevelDiagram x_* (x_* + 1) f`.
In particular, this extended-$0$-dimensional convention retains the global extremum pair
$(\inf f, \sup f)$ whenever $\inf f < \sup f$, so precomposition by a degree-$N$ covering map
scales the diagram cleanly by $N$ (rather than producing $N - 1$ finite ordinary $H_0$ bars).
We establish basepoint independence, translation and diagonal-shift equivariance, the
degree-$N$ covering multiplicity law, monotone circle reparametrization homogeneity, global
$L^\infty$ bottleneck stability, global extremum support bounds, and periodic sawtooth
realizability.

## Main definitions

* `AlgebraicTopology.circleSublevelDiagram`: zero-dimensional sublevel persistence diagram of a
  continuous $1$-periodic function $f : \mathbb{R} \to \mathbb{R}$.

## Main results

* `AlgebraicTopology.circleSublevelDiagram_eq_sublevelDiagram_of_forall_le`,
  `AlgebraicTopology.circleSublevelDiagram_eq_sublevelDiagram_zero_one`: independence from the
  chosen global maximizer.
* `AlgebraicTopology.circleSublevelDiagram_const`,
  `AlgebraicTopology.circleSublevelDiagram_add_const`,
  `AlgebraicTopology.circleSublevelDiagram_comp_add_right`: vanishing on constants, diagonal-shift
  equivariance, and translation invariance.
* `AlgebraicTopology.circleSublevelDiagram_mul_nat`,
  `AlgebraicTopology.circleSublevelDiagram_comp_monotoneOn_reparam`,
  `AlgebraicTopology.circleSublevelDiagram_comp_reparam`: degree-$N$ covering multiplicity law and
  monotone circle reparametrization homogeneity.
* `AlgebraicTopology.isBottleneckMatched_circleSublevelDiagram`: global $L^\infty$ bottleneck
  stability.
* `AlgebraicTopology.supp_circleSublevelDiagram_subset_Icc`,
  `AlgebraicTopology.min_max_mem_supp_circleSublevelDiagram`: global extremum support bounds.
* `AlgebraicTopology.exists_periodic_realizing_diagram`: periodic sawtooth realizability for
  finite-support persistence diagrams.

## References

* David Cohen-Steiner, Herbert Edelsbrunner, and John Harer, *Stability of Persistence Diagrams*,
  Discrete & Computational Geometry **37** (2007), no. 1, 103–120, doi:10.1007/s00454-006-1276-5.
* Herbert Edelsbrunner and John Harer, *Computational Topology: An Introduction*,
  American Mathematical Society, Providence, RI, 2010.
* Thomas Bonis, Frédéric Chazal, Bertrand Michel, Wojciech Reise, *Topological phase estimation
  method for reparameterized periodic functions*, arXiv:2205.14390 (2022) (source licensed under
  CC BY 4.0).
-/

public section

namespace AlgebraicTopology

private noncomputable def plInterp : {n : ℕ} → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℝ → ℝ
  | 0, _, v, _ => v 0
  | n + 1, z, v, x =>
    if x ≤ z ⟨n, by omega⟩ then
      plInterp (fun i : Fin (n + 1) ↦ z i.castSucc) (fun i : Fin (n + 1) ↦ v i.castSucc) x
    else
      v ⟨n, by omega⟩ + (v (Fin.last (n + 1)) - v ⟨n, by omega⟩) *
        (x - z ⟨n, by omega⟩) / (z (Fin.last (n + 1)) - z ⟨n, by omega⟩)

private lemma plInterp_apply_vertex :
    ∀ {n : ℕ} {z v : Fin (n + 1) → ℝ} (_ : StrictMono z) (i : Fin (n + 1)),
      plInterp z v (z i) = v i
  | 0, _, _, _, i => by rw [Fin.eq_zero i]; rfl
  | n + 1, z, v, hz, i => by
    dsimp [plInterp]; by_cases htop : i = Fin.last (n + 1)
    · subst htop
      have hlt : z ⟨n, by omega⟩ < z (Fin.last (n + 1)) := hz (by change n < n + 1; omega)
      rw [ite_eq_right_iff.mpr fun hle ↦ absurd hlt (not_lt_of_ge hle)]
      have hne : z (Fin.last (n + 1)) - z ⟨n, by omega⟩ ≠ 0 := sub_ne_zero.mpr hlt.ne'
      field_simp [hne]; ring
    · obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last htop
      have hle : z j.castSucc ≤ z ⟨n, by omega⟩ :=
        hz.monotone (Fin.mk_le_mk.mpr (Nat.le_of_lt_succ j.isLt))
      rw [ite_eq_left_iff.mpr fun hn ↦ (hn hle).elim]
      exact plInterp_apply_vertex (hz.comp fun _ _ h ↦ Fin.castSucc_lt_castSucc_iff.mpr h) j

private lemma continuous_plInterp :
    ∀ {n : ℕ} {z v : Fin (n + 1) → ℝ} (_ : StrictMono z), Continuous (plInterp z v)
  | 0, _, _, _ => continuous_const
  | n + 1, z, v, hz => by
    dsimp [plInterp]
    have hz' : StrictMono (fun i : Fin (n + 1) ↦ z i.castSucc) :=
      hz.comp fun _ _ h ↦ Fin.castSucc_lt_castSucc_iff.mpr h
    refine Continuous.if_le (continuous_plInterp hz') (by fun_prop) continuous_id
      continuous_const fun x hx ↦ ?_
    have hpt := plInterp_apply_vertex (v := fun i : Fin (n + 1) ↦ v i.castSucc) hz' (Fin.last n)
    change plInterp (fun i ↦ z i.castSucc) (fun i ↦ v i.castSucc) (z ⟨n, by omega⟩) =
      v ⟨n, by omega⟩ at hpt
    rw [hx, hpt, sub_self, mul_zero, zero_div, add_zero]

private lemma plInterp_linear :
    ∀ {n : ℕ} (z v w : Fin (n + 1) → ℝ) (a b x : ℝ),
      plInterp z (fun i ↦ a * v i + b * w i) x = a * plInterp z v x + b * plInterp z w x
  | 0, _, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, a, b, x => by
    dsimp [plInterp]; split_ifs
    · exact plInterp_linear _ _ _ a b x
    · ring

private lemma plInterp_affine_val {n : ℕ} (z v w : Fin (n + 1) → ℝ) (t x : ℝ) :
    plInterp z (fun i ↦ (1 - t) * v i + t * w i) x =
      (1 - t) * plInterp z v x + t * plInterp z w x :=
  plInterp_linear z v w (1 - t) t x

private lemma plInterp_eq_on_Icc :
    ∀ {n : ℕ} {z v : Fin (n + 1) → ℝ} (_ : StrictMono z) (j : Fin n) {x : ℝ}
      (_ : x ∈ Set.Icc (z j.castSucc) (z j.succ)),
      plInterp z v x = v j.castSucc +
        (v j.succ - v j.castSucc) * (x - z j.castSucc) / (z j.succ - z j.castSucc)
  | 0, _, _, _, j, _, _ => Fin.elim0 j
  | n + 1, z, v, hz, j, x, hx => by
    dsimp [plInterp]
    have hz' : StrictMono (fun i : Fin (n + 1) ↦ z i.castSucc) :=
      hz.comp fun _ _ h ↦ Fin.castSucc_lt_castSucc_iff.mpr h
    by_cases htop : j = Fin.last n
    · subst htop
      have hcs : (Fin.last n).castSucc = (⟨n, by omega⟩ : Fin (n + 2)) := rfl
      have hsc : (Fin.last n).succ = Fin.last (n + 1) := rfl
      rw [hcs, hsc] at hx ⊢; rcases eq_or_lt_of_le hx.1 with rfl | hgt
      · have hpt := plInterp_apply_vertex (v := fun i : Fin (n + 1) ↦ v i.castSucc) hz' (Fin.last n)
        change plInterp (fun i ↦ z i.castSucc) (fun i ↦ v i.castSucc) (z ⟨n, by omega⟩) =
          v ⟨n, by omega⟩ at hpt
        rw [ite_eq_left_iff.mpr fun hn ↦ (hn le_rfl).elim, hpt, sub_self, mul_zero, zero_div,
          add_zero]
      · rw [ite_eq_right_iff.mpr fun hle ↦ (not_lt_of_ge hle hgt).elim]
    · obtain ⟨q, rfl⟩ := Fin.eq_castSucc_of_ne_last htop
      have hle_last : q.succ.castSucc ≤ (⟨n, by omega⟩ : Fin (n + 2)) :=
        Fin.mk_le_mk.mpr (by have := q.isLt; omega)
      rw [ite_eq_left_iff.mpr fun hn ↦ (hn (hx.2.trans (hz.monotone hle_last))).elim]
      exact plInterp_eq_on_Icc hz' q hx

private lemma plInterp_strictMono_or_strictAnti {n : ℕ} {z v : Fin (n + 1) → ℝ}
    (hz : StrictMono z) (j : Fin n) (hne : v j.castSucc ≠ v j.succ) :
    StrictMonoOn (plInterp z v) (Set.Icc (z j.castSucc) (z j.succ)) ∨
      StrictAntiOn (plInterp z v) (Set.Icc (z j.castSucc) (z j.succ)) := by
  have hden : 0 < z j.succ - z j.castSucc := sub_pos.mpr (hz Fin.castSucc_lt_succ)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine Or.inl fun x hx y hy hxy ↦ ?_
    rw [plInterp_eq_on_Icc hz j hx, plInterp_eq_on_Icc hz j hy]
    linarith [div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith : x - z j.castSucc <
      y - z j.castSucc) (by linarith : 0 < v j.succ - v j.castSucc)) hden]
  · refine Or.inr fun x hx y hy hxy ↦ ?_
    rw [plInterp_eq_on_Icc hz j hx, plInterp_eq_on_Icc hz j hy]
    linarith [div_lt_div_of_pos_right (mul_lt_mul_of_neg_left (by linarith : x - z j.castSucc <
      y - z j.castSucc) (by linarith : v j.succ - v j.castSucc < 0)) hden]

private lemma plInterp_seg_monotone_or_antitone {n : ℕ} {z v : Fin (n + 1) → ℝ}
    (hz : StrictMono z) (j : Fin n) :
    MonotoneOn (plInterp z v) (Set.Icc (z j.castSucc) (z j.succ)) ∨
      AntitoneOn (plInterp z v) (Set.Icc (z j.castSucc) (z j.succ)) := by
  by_cases hne : v j.castSucc = v j.succ
  · exact Or.inl fun x hx y hy _ ↦ by
      rw [plInterp_eq_on_Icc hz j hx, plInterp_eq_on_Icc hz j hy, hne]; simp
  · exact (plInterp_strictMono_or_strictAnti hz j hne).imp
      StrictMonoOn.monotoneOn StrictAntiOn.antitoneOn

private lemma exists_seg_of_mem_Icc :
    ∀ {n : ℕ} {z : Fin (n + 1) → ℝ} (_ : StrictMono z) (_ : 0 < n) {x : ℝ}
      (_ : x ∈ Set.Icc (z 0) (z (Fin.last n))),
      ∃ j : Fin n, x ∈ Set.Icc (z j.castSucc) (z j.succ)
  | 0, _, _, hn, _, _ => absurd hn (lt_irrefl 0)
  | n + 1, z, hz, _, x, hx => by
    by_cases hle : x ≤ z ⟨n, by omega⟩
    · rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exact ⟨0, hx.1, hle.trans (hz.monotone (Fin.zero_le _))⟩
      · obtain ⟨q, hq⟩ := exists_seg_of_mem_Icc
          (hz.comp fun _ _ h ↦ Fin.castSucc_lt_castSucc_iff.mpr h) hpos ⟨hx.1, hle⟩
        exact ⟨q.castSucc, hq⟩
    · push Not at hle; exact ⟨Fin.last n, hle.le, hx.2⟩

private lemma plInterp_bdd_of_mem_Icc {n : ℕ} {z v : Fin (n + 1) → ℝ} (hz : StrictMono z)
    {m M x : ℝ} (hx : x ∈ Set.Icc (z 0) (z (Fin.last n))) (hv : ∀ i, m ≤ v i ∧ v i ≤ M) :
    m ≤ plInterp z v x ∧ plInterp z v x ≤ M := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact hv 0
  · obtain ⟨j, hj⟩ := exists_seg_of_mem_Icc hz hn hx
    have h1 := plInterp_apply_vertex (v := v) hz j.castSucc ▸ hv j.castSucc
    have h2 := plInterp_apply_vertex (v := v) hz j.succ ▸ hv j.succ
    rcases plInterp_seg_monotone_or_antitone (v := v) hz j with hinc | hdec
    · exact ⟨h1.1.trans (hinc ⟨le_rfl, hj.1.trans hj.2⟩ hj hj.1),
        (hinc hj ⟨hj.1.trans hj.2, le_rfl⟩ hj.2).trans h2.2⟩
    · exact ⟨h2.1.trans (hdec hj ⟨hj.1.trans hj.2, le_rfl⟩ hj.2),
        (hdec ⟨le_rfl, hj.1.trans hj.2⟩ hj hj.1).trans h1.2⟩

private lemma plInterp_dist_le_of_seg {n : ℕ} {z : Fin (n + 1) → ℝ} {f : ℝ → ℝ}
    (hz : StrictMono z) (j : Fin n) {x δ : ℝ} (hx : x ∈ Set.Icc (z j.castSucc) (z j.succ))
    (h1 : |f (z j.castSucc) - f x| ≤ δ) (h2 : |f (z j.succ) - f x| ≤ δ) :
    |plInterp z (f ∘ z) x - f x| ≤ δ := by
  have hden : 0 < z j.succ - z j.castSucc := sub_pos.mpr (hz Fin.castSucc_lt_succ)
  let t := (x - z j.castSucc) / (z j.succ - z j.castSucc)
  have ht0 : 0 ≤ t := div_nonneg (by linarith [hx.1]) hden.le
  have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith [hx.2])
  have heq : plInterp z (f ∘ z) x - f x =
      (1 - t) * (f (z j.castSucc) - f x) + t * (f (z j.succ) - f x) := by
    rw [plInterp_eq_on_Icc hz j hx]; dsimp [t]; field_simp [hden.ne']; ring
  rw [heq]; refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
  linarith [mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 - t),
    mul_le_mul_of_nonneg_left h2 ht0]

private noncomputable def dyadicPt (a b : ℝ) (k : ℕ) (i : Fin (2 ^ k + 1)) : ℝ :=
  a + (b - a) * (i.val : ℝ) / (2 ^ k : ℝ)

private lemma dyadicPt_zero (a b : ℝ) (k : ℕ) : dyadicPt a b k 0 = a := by simp [dyadicPt]

private lemma dyadicPt_last (a b : ℝ) (k : ℕ) : dyadicPt a b k (Fin.last (2 ^ k)) = b := by
  have hne : (2 : ℝ) ^ k ≠ 0 := by positivity
  dsimp [dyadicPt, Fin.last]; push_cast; field_simp [hne]; ring

private lemma dyadicPt_mem_Icc {a b : ℝ} (hab : a ≤ b) (k : ℕ) (i : Fin (2 ^ k + 1)) :
    dyadicPt a b k i ∈ Set.Icc a b := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hi : (i.val : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  refine ⟨le_add_of_nonneg_right (div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _))
    hpos.le), ?_⟩
  dsimp [dyadicPt]
  linarith [(div_le_iff₀ hpos).mpr (mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hab))]

private lemma strictMono_dyadicPt {a b : ℝ} (hab : a < b) (k : ℕ) :
    StrictMono (dyadicPt a b k) := fun i j hij ↦ by
  dsimp [dyadicPt]
  linarith [div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hij)
    (by linarith : 0 < b - a)) (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]

private lemma dyadicPt_step (a b : ℝ) (k : ℕ) (j : Fin (2 ^ k)) :
    dyadicPt a b k j.succ - dyadicPt a b k j.castSucc = (b - a) / (2 ^ k : ℝ) := by
  have hne : (2 : ℝ) ^ k ≠ 0 := by positivity
  dsimp [dyadicPt]; push_cast; field_simp [hne]; ring

private noncomputable def modulusSet (a b : ℝ) (f : ℝ → ℝ) (k : ℕ) : Set ℝ :=
  (fun p : ℝ × ℝ ↦ |f p.1 - f p.2|) ''
    {p ∈ Set.Icc a b ×ˢ Set.Icc a b | |p.1 - p.2| ≤ (b - a) / (2 ^ k : ℝ)}

private noncomputable def modulusSeq (a b : ℝ) (f : ℝ → ℝ) (k : ℕ) : ℝ := sSup (modulusSet a b f k)

private lemma modulusSet_nonempty {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) (k : ℕ) :
    (modulusSet a b f k).Nonempty :=
  ⟨0, (a, a), ⟨⟨⟨le_rfl, hab⟩, ⟨le_rfl, hab⟩⟩,
    by simp [div_nonneg (sub_nonneg.mpr hab) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)]⟩, by simp⟩

private lemma modulusSet_bddAbove {a b : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (k : ℕ) : BddAbove (modulusSet a b f k) :=
  ((isCompact_Icc.prod isCompact_Icc).bddAbove_image (continuous_abs.comp_continuousOn
    ((hf.comp continuousOn_fst fun _ hp ↦ (Set.mem_prod.mp hp).1).sub
      (hf.comp continuousOn_snd fun _ hp ↦ (Set.mem_prod.mp hp).2)))).mono
    (Set.image_mono fun _ hp ↦ (Set.mem_sep_iff.mp hp).1)

private lemma modulusSeq_nonneg {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (k : ℕ) : 0 ≤ modulusSeq a b f k :=
  le_csSup (modulusSet_bddAbove hf k) ⟨(a, a), ⟨⟨⟨le_rfl, hab⟩, ⟨le_rfl, hab⟩⟩,
    by simp [div_nonneg (sub_nonneg.mpr hab) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)]⟩, by simp⟩

private lemma abs_sub_le_modulusSeq {a b : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b))
    {k : ℕ} {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b)
    (hxy : |x - y| ≤ (b - a) / (2 ^ k : ℝ)) : |f x - f y| ≤ modulusSeq a b f k :=
  le_csSup (modulusSet_bddAbove hf k) ⟨(x, y), ⟨⟨hx, hy⟩, hxy⟩, rfl⟩

private lemma tendsto_modulusSeq {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    Filter.Tendsto (modulusSeq a b f) Filter.atTop (nhds 0) := by
  have huc := Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hf)
  rw [tendsto_order]; refine ⟨fun c hc ↦ Filter.Eventually.of_forall fun k ↦
    lt_of_lt_of_le hc (modulusSeq_nonneg hab hf k), fun ε hε ↦ ?_⟩
  obtain ⟨η, hη_pos, hη⟩ := huc (ε / 2) (half_pos hε)
  obtain ⟨K, hK⟩ := exists_nat_gt ((b - a) / η)
  refine Filter.eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
  have hpow : (K : ℝ) < (2 : ℝ) ^ k :=
    (Nat.cast_le.mpr hk).trans_lt (by exact_mod_cast Nat.lt_two_pow_self)
  have hstep_lt : (b - a) / (2 ^ k : ℝ) < η := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]; nlinarith [(div_lt_iff₀ hη_pos).mp hK]
  have hsup_le : modulusSeq a b f k ≤ ε / 2 := csSup_le (modulusSet_nonempty hab f k) fun _ ↦ by
    rintro ⟨⟨x, y⟩, ⟨⟨hx, hy⟩, hxy⟩, rfl⟩
    exact (by simpa [Real.dist_eq] using
      (hη x hx y hy (by rw [Real.dist_eq]; exact hxy.trans_lt hstep_lt)).le)
  linarith

private lemma plInterp_dyadic_sub_le {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    |plInterp (dyadicPt a b k) (dyadicVec a b f k) x - f x| ≤ modulusSeq a b f k := by
  obtain ⟨j, hj⟩ := exists_seg_of_mem_Icc (strictMono_dyadicPt hab k) (by positivity)
    (by rwa [dyadicPt_zero, dyadicPt_last])
  have hstep := dyadicPt_step a b k j
  rw [show dyadicVec a b f k = f ∘ dyadicPt a b k from by ext i; rw [dyadicVec_apply]; rfl]
  refine plInterp_dist_le_of_seg (strictMono_dyadicPt hab k) j hj
    (abs_sub_le_modulusSeq hf (dyadicPt_mem_Icc hab.le k j.castSucc) hx ?_)
    (abs_sub_le_modulusSeq hf (dyadicPt_mem_Icc hab.le k j.succ) hx ?_) <;>
  · rw [abs_le]; constructor <;> linarith [hj.1, hj.2, hstep]

/-! ### Circle / 1-periodic sublevel persistence diagram -/

private lemma periodic_fract_eq {f : ℝ → ℝ} (hf : Function.Periodic f 1) (x : ℝ) :
    f (Int.fract x) = f x := by
  have h := (hf.int_mul ⌊x⌋) (Int.fract x); rw [mul_one, Int.fract_add_floor] at h; exact h.symm

private lemma fract_mem_Icc (x : ℝ) : Int.fract x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩

private lemma exists_forall_le_of_periodic {f : ℝ → ℝ} (hf_per : Function.Periodic f 1)
    (hf_cont : Continuous f) : ∃ x₀ ∈ Set.Icc (0 : ℝ) 1, ∀ x, f x ≤ f x₀ := by
  obtain ⟨x₀, hx₀_mem, hx₀⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hf_cont.continuousOn
  exact ⟨x₀, hx₀_mem, fun x ↦ periodic_fract_eq hf_per x ▸ hx₀ (fract_mem_Icc x)⟩

private lemma continuous_of_periodic_continuousOn_Icc {g : ℝ → ℝ} (hg : Function.Periodic g 1)
    (hc : ContinuousOn g (Set.Icc 0 1)) : Continuous g := by
  refine (Metric.uniformContinuous_iff.mpr fun ε hε ↦ ?_).continuous
  obtain ⟨δ₀, hδ₀, hunif⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) (ε / 2) (half_pos hε)
  refine ⟨min (1 / 2) δ₀, lt_min (by norm_num) hδ₀, fun x y hxy ↦ ?_⟩
  have hxy1 : |x - y| < 1 / 2 := by simpa [Real.dist_eq] using hxy.trans_le (min_le_left _ _)
  have hxy2 : |x - y| < δ₀ := by simpa [Real.dist_eq] using hxy.trans_le (min_le_right _ _)
  rw [abs_lt] at hxy1 hxy2
  let u := Int.fract x; let v := Int.fract y
  have hu0 := Int.fract_nonneg x; have hu1 := Int.fract_lt_one x
  have hv0 := Int.fract_nonneg y; have hv1 := Int.fract_lt_one y
  have hg10 : g 1 = g 0 := by have h := hg 0; rwa [zero_add] at h
  rw [← periodic_fract_eq hg x, ← periodic_fract_eq hg y]
  let k : ℤ := ⌊x⌋ - ⌊y⌋
  have hx_fl := Int.fract_add_floor x; have hy_fl := Int.fract_add_floor y
  have hk_eq : (k : ℝ) = (x - y) - (u - v) := by dsimp [k]; push_cast; linarith
  have hk_lt : k < 2 := (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith)
  have hk_gt : -2 < k := (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith)
  have hk_cases : k = 0 ∨ k = 1 ∨ k = -1 := by omega
  rcases hk_cases with hk0 | hk1 | hkm1
  · have huv : u - v = x - y := by rw [hk0, Int.cast_zero] at hk_eq; linarith
    exact (hunif u ⟨hu0, hu1.le⟩ v ⟨hv0, hv1.le⟩
      (by rw [Real.dist_eq, huv, abs_lt]; exact hxy2)).trans (half_lt_self hε)
  · have huv : u + (1 - v) = x - y := by rw [hk1, Int.cast_one] at hk_eq; linarith
    have d1 := hunif u ⟨hu0, hu1.le⟩ 0 ⟨le_rfl, zero_le_one⟩
      (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    have d2 := hunif 1 ⟨zero_le_one, le_rfl⟩ v ⟨hv0, hv1.le⟩
      (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rw [hg10] at d2; linarith [dist_triangle (g u) (g 0) (g v)]
  · have huv : (1 - u) + v = y - x := by rw [hkm1, Int.cast_neg, Int.cast_one] at hk_eq; linarith
    have d1 := hunif u ⟨hu0, hu1.le⟩ 1 ⟨zero_le_one, le_rfl⟩
      (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    have d2 := hunif 0 ⟨le_rfl, zero_le_one⟩ v ⟨hv0, hv1.le⟩
      (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    have htr := dist_triangle (g u) (g 1) (g v); rw [hg10] at d1 htr; linarith

private lemma sublevelDiagram_shift_arg {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : Continuous f) (c : ℝ) :
    sublevelDiagram a b (fun x ↦ f (x + c)) = sublevelDiagram (a + c) (b + c) f :=
  sublevelDiagram_comp_monotoneOn (γ := fun x ↦ x + c) hab (by linarith) hf.continuousOn
    (continuous_id.add continuous_const).continuousOn (fun _ _ _ _ h ↦ by dsimp; linarith) rfl rfl

/-- Zero-dimensional sublevel persistence diagram of a continuous $1$-periodic function
$f : \mathbb{R} \to \mathbb{R}$ (representing a continuous map $S^1 = \mathbb{R}/\mathbb{Z} \to
\mathbb{R}$), defined by cutting $S^1$ at a global maximizer $x_* \in [0, 1]$ of $f$ and taking
`sublevelDiagram x_* (x_* + 1) f` (defaulting to $0$ outside continuous $1$-periodic inputs).
Because the cut interval includes the global extremum pair $(\inf f, \sup f)$ whenever
$\inf f < \sup f$, this captures the extended-$0$-dimensional persistence diagram on $S^1$. -/
noncomputable def circleSublevelDiagram (f : ℝ → ℝ) : LocallyFiniteDiagram := by
  classical
  exact if h : Function.Periodic f 1 ∧ Continuous f then
    let xStar := Classical.choose (exists_forall_le_of_periodic h.1 h.2)
    sublevelDiagram xStar (xStar + 1) f
  else 0

/-- Independence of basepoint maximizer: for any global maximizer $x_0$ of a continuous
$1$-periodic function $f$, `circleSublevelDiagram f = sublevelDiagram x₀ (x₀ + 1) f`. -/
theorem circleSublevelDiagram_eq_sublevelDiagram_of_forall_le {f : ℝ → ℝ}
    (hf_per : Function.Periodic f 1) (hf_cont : Continuous f) {x₀ : ℝ} (hx₀ : ∀ x, f x ≤ f x₀) :
    circleSublevelDiagram f = sublevelDiagram x₀ (x₀ + 1) f := by
  classical
  have h : Function.Periodic f 1 ∧ Continuous f := ⟨hf_per, hf_cont⟩
  let xStar := Classical.choose (exists_forall_le_of_periodic h.1 h.2)
  have hxStar := (Classical.choose_spec (exists_forall_le_of_periodic h.1 h.2)).2
  have hdef : circleSublevelDiagram f = sublevelDiagram xStar (xStar + 1) f := by
    unfold circleSublevelDiagram; split_ifs; rfl
  rw [hdef]
  let k : ℤ := ⌊x₀ - xStar⌋; let y₀ := x₀ - (k : ℝ)
  have hy₀_ge : xStar ≤ y₀ := by linarith [Int.floor_le (x₀ - xStar)]
  have hy₀_le : y₀ ≤ xStar + 1 := by linarith [Int.lt_floor_add_one (x₀ - xStar)]
  have hfy₀ : f y₀ = f x₀ := by have hs := hf_per.sub_int_mul_eq (x := x₀) k; rwa [mul_one] at hs
  have hc1 := sublevelDiagram_concat_at_max hy₀_ge hy₀_le hf_cont.continuousOn rfl
    fun x _ ↦ hfy₀ ▸ hx₀ x
  have hc2 := sublevelDiagram_concat_at_max hy₀_le (by linarith : xStar + 1 ≤ y₀ + 1)
    hf_cont.continuousOn rfl fun x _ ↦ (hf_per xStar).symm ▸ hxStar x
  have hsh1 : sublevelDiagram (xStar + 1) (y₀ + 1) f = sublevelDiagram xStar y₀ f := by
    rw [← sublevelDiagram_shift_arg hy₀_ge hf_cont 1, hf_per.funext]
  have hshk : sublevelDiagram y₀ (y₀ + 1) f = sublevelDiagram x₀ (x₀ + 1) f := by
    have hk_per : (fun x ↦ f (x + (k : ℝ))) = f := funext fun x ↦ by
      have hi := (hf_per.int_mul k) x; rwa [mul_one] at hi
    rw [show sublevelDiagram y₀ (y₀ + 1) f = sublevelDiagram y₀ (y₀ + 1) (fun x ↦ f (x + (k : ℝ)))
      from by rw [hk_per], sublevelDiagram_shift_arg (by linarith) hf_cont (k : ℝ),
      show y₀ + (k : ℝ) = x₀ by linarith, show y₀ + 1 + (k : ℝ) = x₀ + 1 by linarith]
  rw [hc1, ← hshk, hc2, hsh1, add_comm]

/-- If $f$ is continuous, $1$-periodic, and maximized on $[0, 1]$ at $0$, then
`circleSublevelDiagram f = sublevelDiagram 0 1 f`. -/
theorem circleSublevelDiagram_eq_sublevelDiagram_zero_one {f : ℝ → ℝ}
    (hf_per : Function.Periodic f 1) (hf_cont : Continuous f) (h0 : ∀ x ∈ Set.Icc 0 1, f x ≤ f 0) :
    circleSublevelDiagram f = sublevelDiagram 0 1 f := by
  rw [circleSublevelDiagram_eq_sublevelDiagram_of_forall_le hf_per hf_cont fun x ↦
    periodic_fract_eq hf_per x ▸ h0 _ (fract_mem_Icc x), zero_add]

/-- On a constant function, `circleSublevelDiagram` vanishes. -/
@[simp]
theorem circleSublevelDiagram_const (c : ℝ) : circleSublevelDiagram (fun _ ↦ c) = 0 := by
  rw [circleSublevelDiagram_eq_sublevelDiagram_zero_one (fun _ ↦ rfl) continuous_const
    (fun _ _ ↦ le_rfl), sublevelDiagram_const]

/-- Adding a constant $c$ shifts `circleSublevelDiagram f` diagonally by $(c, c)$. -/
theorem circleSublevelDiagram_add_const (f : ℝ → ℝ) (c : ℝ) :
    circleSublevelDiagram (fun x ↦ f x + c) = (circleSublevelDiagram f).shiftDiag c := by
  classical
  by_cases hf : Function.Periodic f 1 ∧ Continuous f
  · obtain ⟨x₀, _, hx₀⟩ := exists_forall_le_of_periodic hf.1 hf.2
    rw [circleSublevelDiagram_eq_sublevelDiagram_of_forall_le hf.1 hf.2 hx₀,
      circleSublevelDiagram_eq_sublevelDiagram_of_forall_le (f := fun x ↦ f x + c)
        (fun x ↦ congrArg (· + c) (hf.1 x)) (hf.2.add continuous_const) (x₀ := x₀)
        (fun x ↦ by linarith [hx₀ x]), sublevelDiagram_add_const]
  · have hnot : ¬ (Function.Periodic (fun x ↦ f x + c) 1 ∧ Continuous (fun x ↦ f x + c)) :=
      fun ⟨hp, hc⟩ ↦ hf ⟨fun x ↦ add_right_cancel (hp x), by
        simpa using (hc.sub (continuous_const : Continuous fun _ : ℝ ↦ c)).congr
          (fun x ↦ add_sub_cancel_right (f x) c)⟩
    have hd1 : circleSublevelDiagram (fun x ↦ f x + c) = 0 := by
      unfold circleSublevelDiagram; exact dite_eq_right_iff.mpr fun h ↦ (hnot h).elim
    have hd2 : circleSublevelDiagram f = 0 := by
      unfold circleSublevelDiagram; exact dite_eq_right_iff.mpr fun h ↦ (hf h).elim
    rw [hd1, hd2, LocallyFiniteDiagram.zero_shiftDiag]

/-- Translation invariance of `circleSublevelDiagram` along $S^1$. -/
theorem circleSublevelDiagram_comp_add_right {f : ℝ → ℝ} (hf_per : Function.Periodic f 1)
    (hf_cont : Continuous f) (c : ℝ) :
    circleSublevelDiagram (fun x ↦ f (x + c)) = circleSublevelDiagram f := by
  obtain ⟨x₀, _, hx₀⟩ := exists_forall_le_of_periodic hf_per hf_cont
  rw [circleSublevelDiagram_eq_sublevelDiagram_of_forall_le hf_per hf_cont hx₀,
    circleSublevelDiagram_eq_sublevelDiagram_of_forall_le (f := fun x ↦ f (x + c))
      (hf_per.add_const c) (hf_cont.comp (continuous_id.add continuous_const)) (x₀ := x₀ - c)
      (fun x ↦ by rw [sub_add_cancel]; exact hx₀ (x + c)),
    sublevelDiagram_shift_arg (by linarith) hf_cont c]
  ring_nf

private lemma sublevelDiagram_add_nat {f : ℝ → ℝ} (hf_per : Function.Periodic f 1)
    (hf_cont : Continuous f) {x₀ : ℝ} (hx₀ : ∀ x, f x ≤ f x₀) :
    ∀ m : ℕ, sublevelDiagram x₀ (x₀ + (m : ℝ)) f = m • circleSublevelDiagram f
  | 0 => by simp
  | k + 1 => by
    have hfk : f (x₀ + (k : ℝ)) = f x₀ := by
      have hn := (hf_per.nat_mul k) x₀; rwa [mul_one] at hn
    rw [show (x₀ + ((k + 1 : ℕ) : ℝ)) = x₀ + (k : ℝ) + 1 by push_cast; ring,
      sublevelDiagram_concat_at_max (a := x₀) (b := x₀ + (k : ℝ)) (c := x₀ + (k : ℝ) + 1)
        (le_add_of_nonneg_right (Nat.cast_nonneg k)) (by linarith) hf_cont.continuousOn rfl
        (fun x _ ↦ hfk ▸ hx₀ x),
      sublevelDiagram_add_nat hf_per hf_cont hx₀ k,
      ← circleSublevelDiagram_eq_sublevelDiagram_of_forall_le hf_per hf_cont (fun x ↦ hfk ▸ hx₀ x),
      succ_nsmul]

/-- **Degree-$N$ covering multiplicity law**: precomposing a continuous $1$-periodic map $f$ with
$x \mapsto N x$ multiplies `circleSublevelDiagram f` by $N$. Because cutting at a global maximizer
includes the extended-$0$-dimensional pair $(\inf f, \sup f)$, all $N$ periods contribute
identically rather than leaving $N - 1$ finite ordinary $H_0$ bars. -/
theorem circleSublevelDiagram_mul_nat {f : ℝ → ℝ} (hf_per : Function.Periodic f 1)
    (hf_cont : Continuous f) (N : ℕ) :
    circleSublevelDiagram (fun x ↦ f ((N : ℝ) * x)) = N • circleSublevelDiagram f := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    obtain ⟨x₀, _, hx₀⟩ := exists_forall_le_of_periodic hf_per hf_cont
    have hg_per : Function.Periodic (fun x ↦ f ((N : ℝ) * x)) 1 := fun x ↦ by
      dsimp; rw [mul_add, mul_one]; have hn := (hf_per.nat_mul N) ((N : ℝ) * x); rwa [mul_one] at hn
    rw [circleSublevelDiagram_eq_sublevelDiagram_of_forall_le hg_per
      (hf_cont.comp (continuous_const.mul continuous_id)) (x₀ := x₀ / (N : ℝ))
      (fun x ↦ by rw [mul_div_cancel₀ x₀ hN_pos.ne']; exact hx₀ _)]
    exact (sublevelDiagram_comp_monotoneOn (a := x₀ / (N : ℝ)) (b := x₀ / (N : ℝ) + 1)
      (c := x₀) (d := x₀ + (N : ℝ)) (γ := fun t ↦ (N : ℝ) * t) (by linarith)
      (le_add_of_nonneg_right hN_pos.le) hf_cont.continuousOn
      (continuous_const.mul continuous_id).continuousOn
      (fun _ _ _ _ h ↦ mul_le_mul_of_nonneg_left h hN_pos.le) (mul_div_cancel₀ x₀ hN_pos.ne')
      (by rw [mul_add, mul_div_cancel₀ x₀ hN_pos.ne', mul_one])).trans
      (sublevelDiagram_add_nat hf_per hf_cont hx₀ N)

/-- **Monotone degree-$N$ circle reparametrization**: if $\gamma : [0, 1] \to [0, N]$ ($N \ge 1$)
is continuous and monotone with $\gamma(0) = 0$ and $\gamma(1) = N$, then the unique
$1$-periodic extension $g$ of $f \circ \gamma$ from $[0, 1]$ is continuous and satisfies
`circleSublevelDiagram g = N • circleSublevelDiagram f`. -/
theorem circleSublevelDiagram_comp_monotoneOn_reparam {f γ g : ℝ → ℝ} {N : ℕ}
    (hf_per : Function.Periodic f 1) (hf_cont : Continuous f) (hN : 0 < N)
    (hγ_mono : MonotoneOn γ (Set.Icc 0 1)) (hγ_cont : ContinuousOn γ (Set.Icc 0 1))
    (hγ0 : γ 0 = 0) (hγ1 : γ 1 = (N : ℝ)) (hg_eq : ∀ t ∈ Set.Icc 0 1, g t = f (γ t))
    (hg_per : Function.Periodic g 1) :
    Continuous g ∧ circleSublevelDiagram g = N • circleSublevelDiagram f := by
  have hg_cont := continuous_of_periodic_continuousOn_Icc hg_per
    ((hf_cont.comp_continuousOn hγ_cont).congr hg_eq)
  refine ⟨hg_cont, ?_⟩
  let Γ : ℝ → ℝ := fun t ↦ γ (Int.fract t) + (⌊t⌋ : ℝ) * (N : ℝ)
  let ψ : ℝ → ℝ := fun t ↦ γ (Int.fract t) - (N : ℝ) * Int.fract t
  have hψ_cont : Continuous ψ := continuous_of_periodic_continuousOn_Icc
    (fun t ↦ by dsimp [ψ]; rw [Int.fract_add_one])
    ((hγ_cont.sub (continuous_const.mul continuous_id).continuousOn).congr fun t ht ↦ by
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · dsimp [ψ]; rw [Int.fract_one, hγ0, hγ1]; ring
      · dsimp [ψ]; rw [Int.fract_eq_self.mpr ⟨ht.1, hlt⟩])
  have hΓ_cont : Continuous Γ := by
    rw [show Γ = fun t ↦ ψ t + (N : ℝ) * t from funext fun t ↦ by
      dsimp [Γ, ψ]; linarith [congrArg (· * (N : ℝ)) (Int.fract_add_floor t)]]
    exact hψ_cont.add (continuous_const.mul continuous_id)
  have hΓ_mono : Monotone Γ := fun s t hst ↦ by
    have hfs := fract_mem_Icc s; have hft := fract_mem_Icc t
    rcases eq_or_lt_of_le (Int.floor_mono hst) with hfl_eq | hfl_lt
    · have hs_fl := Int.fract_add_floor s; have ht_fl := Int.fract_add_floor t
      dsimp [Γ]; rw [hfl_eq] at hs_fl ⊢; linarith [hγ_mono hfs hft (by linarith)]
    · have hfl_step : (⌊s⌋ : ℝ) + 1 ≤ (⌊t⌋ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hfl_lt
      have h1 := hγ1 ▸ hγ_mono hfs ⟨zero_le_one, le_rfl⟩ hfs.2
      have h2 := hγ0 ▸ hγ_mono ⟨le_rfl, zero_le_one⟩ hft hft.1
      have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      dsimp [Γ]; nlinarith [hN0]
  have hg_Γ : ∀ t, g t = f (Γ t) := fun t ↦ by
    rw [← periodic_fract_eq hg_per t, hg_eq _ (fract_mem_Icc t)]
    dsimp [Γ]; rw [show (⌊t⌋ : ℝ) * (N : ℝ) = ((⌊t⌋ * (N : ℤ) : ℤ) : ℝ) * 1 by push_cast; ring]
    exact ((hf_per.int_mul (⌊t⌋ * (N : ℤ))) _).symm
  obtain ⟨x₀, hx₀_Icc, hx₀⟩ := exists_forall_le_of_periodic hf_per hf_cont
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hΓ0 : Γ 0 = 0 := by dsimp [Γ]; rw [Int.fract_zero, Int.floor_zero, hγ0]; ring
  have hΓ1 : Γ 1 = (N : ℝ) := by dsimp [Γ]; rw [Int.fract_one, Int.floor_one, hγ0]; ring
  obtain ⟨t₀, _, hΓt₀⟩ := intermediate_value_Icc zero_le_one hΓ_cont.continuousOn
    ⟨hΓ0 ▸ hx₀_Icc.1, hΓ1.symm ▸ hx₀_Icc.2.trans hN1⟩
  have hΓ_shift : Γ (t₀ + 1) = x₀ + (N : ℝ) := by
    dsimp [Γ] at hΓt₀ ⊢; rw [Int.fract_add_one, Int.floor_add_one]; push_cast; linarith
  rw [circleSublevelDiagram_eq_sublevelDiagram_of_forall_le hg_per hg_cont
      (fun t ↦ by rw [hg_Γ t, hg_Γ t₀, hΓt₀]; exact hx₀ (Γ t)),
    show g = f ∘ Γ from funext hg_Γ,
    sublevelDiagram_comp_monotoneOn (by linarith) (le_add_of_nonneg_right (Nat.cast_nonneg N))
      hf_cont.continuousOn hΓ_cont.continuousOn (fun _ _ _ _ h ↦ hΓ_mono h) hΓt₀ hΓ_shift,
    sublevelDiagram_add_nat hf_per hf_cont hx₀ N]

/-- **Strictly monotone degree-$N$ circle reparametrization**: specialization of
`circleSublevelDiagram_comp_monotoneOn_reparam` to a strictly increasing reparametrization
$\gamma : [0, 1] \to [0, N]$ ($N \ge 1$). -/
theorem circleSublevelDiagram_comp_reparam {f γ g : ℝ → ℝ} {N : ℕ}
    (hf_per : Function.Periodic f 1) (hf_cont : Continuous f) (hN : 0 < N)
    (hγ_mono : StrictMonoOn γ (Set.Icc 0 1)) (hγ_cont : ContinuousOn γ (Set.Icc 0 1))
    (hγ0 : γ 0 = 0) (hγ1 : γ 1 = (N : ℝ)) (hg_eq : ∀ t ∈ Set.Icc 0 1, g t = f (γ t))
    (hg_per : Function.Periodic g 1) :
    Continuous g ∧ circleSublevelDiagram g = N • circleSublevelDiagram f :=
  circleSublevelDiagram_comp_monotoneOn_reparam hf_per hf_cont hN hγ_mono.monotoneOn hγ_cont
    hγ0 hγ1 hg_eq hg_per

private lemma plInterp_sub {n : ℕ} (z v w : Fin (n + 1) → ℝ) (x : ℝ) :
    plInterp z (fun i ↦ v i - w i) x = plInterp z v x - plInterp z w x := by
  simpa [sub_eq_add_neg] using plInterp_linear z v w 1 (-1) x

private noncomputable def periodicPL {n : ℕ} (z v : Fin (n + 1) → ℝ) (x : ℝ) : ℝ :=
  plInterp z v (Int.fract x)

private lemma periodicPL_periodic {n : ℕ} (z v : Fin (n + 1) → ℝ) :
    Function.Periodic (periodicPL z v) 1 := fun x ↦ by
  dsimp [periodicPL]; rw [Int.fract_add_one]

private lemma periodicPL_eqOn_Icc {n : ℕ} {z v : Fin (n + 1) → ℝ} (hz : StrictMono z)
    (hz0 : z 0 = 0) (hzn : z (Fin.last n) = 1) (hvend : v 0 = v (Fin.last n)) :
    Set.EqOn (periodicPL z v) (plInterp z v) (Set.Icc 0 1) := fun x hx ↦ by
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · dsimp [periodicPL]; rw [Int.fract_one, ← hz0, plInterp_apply_vertex hz 0,
      ← hzn, plInterp_apply_vertex hz (Fin.last n), hvend]
  · dsimp [periodicPL]; rw [Int.fract_eq_self.mpr ⟨hx.1, hlt⟩]

private lemma continuous_periodicPL {n : ℕ} {z v : Fin (n + 1) → ℝ} (hz : StrictMono z)
    (hz0 : z 0 = 0) (hzn : z (Fin.last n) = 1) (hvend : v 0 = v (Fin.last n)) :
    Continuous (periodicPL z v) :=
  continuous_of_periodic_continuousOn_Icc (periodicPL_periodic z v)
    ((continuous_plInterp hz).continuousOn.congr (periodicPL_eqOn_Icc hz hz0 hzn hvend))

private lemma periodicPL_bdd {n : ℕ} {z v : Fin (n + 1) → ℝ} (hz : StrictMono z)
    (hz0 : z 0 = 0) (hzn : z (Fin.last n) = 1) {m M : ℝ}
    (hv : ∀ i, m ≤ v i ∧ v i ≤ M) (x : ℝ) :
    m ≤ periodicPL z v x ∧ periodicPL z v x ≤ M :=
  plInterp_bdd_of_mem_Icc hz ⟨hz0 ▸ (fract_mem_Icc x).1, hzn ▸ (fract_mem_Icc x).2⟩ hv

private lemma isBottleneckMatched_circleSublevelDiagram_coarse {h₁ h₂ : ℝ → ℝ} {ε : ℝ}
    (hh₁_per : Function.Periodic h₁ 1) (hh₁_cont : Continuous h₁)
    (hh₂_per : Function.Periodic h₂ 1) (hh₂_cont : Continuous h₂)
    (hε : 0 ≤ ε) (hh : ∀ x, |h₁ x - h₂ x| ≤ ε) :
    IsBottleneckMatched (circleSublevelDiagram h₁) (circleSublevelDiagram h₂) (5 * ε) := by
  obtain ⟨x₁, _, hx₁⟩ := exists_forall_le_of_periodic hh₁_per hh₁_cont
  obtain ⟨x₂, _, hx₂⟩ := exists_forall_le_of_periodic hh₂_per hh₂_cont
  let hCap : ℝ → ℝ := fun x ↦ min (h₂ x) (h₂ x₁)
  have hCap_per : Function.Periodic hCap 1 := fun x ↦ by dsimp [hCap]; rw [hh₂_per x]
  have hCap_cont := hh₂_cont.min (continuous_const (y := h₂ x₁))
  have herr_cap : ∀ x, |h₂ x - hCap x| ≤ 2 * ε := fun x ↦ by
    have d1 := (abs_le.mp (hh x)).1; have d2 := (abs_le.mp (hh x₁)).2
    dsimp [hCap]; rcases le_total (h₂ x) (h₂ x₁) with hle | hge
    · rw [min_eq_left hle, sub_self, abs_zero]; linarith
    · rw [min_eq_right hge, abs_of_nonneg (sub_nonneg.mpr hge)]; linarith [hx₁ x]
  have hm1 : IsBottleneckMatched (circleSublevelDiagram h₁) (sublevelDiagram x₁ (x₁ + 1) h₂) ε := by
    rw [circleSublevelDiagram_eq_sublevelDiagram_of_forall_le hh₁_per hh₁_cont hx₁]
    exact isBottleneckMatched_sublevelDiagram (by linarith) hh₁_cont.continuousOn
      hh₂_cont.continuousOn hε fun x _ ↦ hh x
  have hm2 : IsBottleneckMatched (sublevelDiagram x₁ (x₁ + 1) h₂)
      (circleSublevelDiagram hCap) (2 * ε) := by
    rw [circleSublevelDiagram_eq_sublevelDiagram_of_forall_le hCap_per hCap_cont fun x ↦ by
      dsimp [hCap]; rw [min_eq_right le_rfl]; exact min_le_right _ _]
    exact isBottleneckMatched_sublevelDiagram (by linarith) hh₂_cont.continuousOn
      hCap_cont.continuousOn (by linarith) fun x _ ↦ herr_cap x
  have hm3 : IsBottleneckMatched (circleSublevelDiagram hCap)
      (circleSublevelDiagram h₂) (2 * ε) := by
    rw [circleSublevelDiagram_eq_sublevelDiagram_of_forall_le hCap_per hCap_cont fun x ↦ by
        dsimp [hCap]; rw [min_eq_right (hx₂ x₁)]; exact min_le_right _ _,
      circleSublevelDiagram_eq_sublevelDiagram_of_forall_le hh₂_per hh₂_cont hx₂]
    exact isBottleneckMatched_sublevelDiagram (by linarith) hCap_cont.continuousOn
      hh₂_cont.continuousOn (by linarith) fun x _ ↦ abs_sub_comm (h₂ x) (hCap x) ▸ herr_cap x
  exact (show ε + 2 * ε + 2 * ε = 5 * ε by ring) ▸ (hm1.trans hm2).trans hm3

/-- **Global $L^\infty$ bottleneck stability of `circleSublevelDiagram`**. -/
theorem isBottleneckMatched_circleSublevelDiagram {f g : ℝ → ℝ} {δ : ℝ}
    (hf_per : Function.Periodic f 1) (hf_cont : Continuous f)
    (hg_per : Function.Periodic g 1) (hg_cont : Continuous g)
    (hδ : 0 ≤ δ) (hfg : ∀ x, |f x - g x| ≤ δ) :
    IsBottleneckMatched (circleSublevelDiagram f) (circleSublevelDiagram g) δ := by
  -- Step 1: Approximate f and g by periodic 2^k-dyadic piecewise-linear interpolants.
  refine isBottleneckMatched_of_tendsto_seq _ _ hδ (by
      simpa using (((tendsto_modulusSeq zero_le_one hf_cont.continuousOn).const_mul 5).add
        tendsto_const_nhds).add ((tendsto_modulusSeq zero_le_one hg_cont.continuousOn).const_mul 5))
    fun k ↦ ?_
  let z := dyadicPt 0 1 k; have hz := strictMono_dyadicPt zero_lt_one k
  have hz0 : z 0 = 0 := dyadicPt_zero 0 1 k
  have hzn : z (Fin.last (2 ^ k)) = 1 := dyadicPt_last 0 1 k
  let vf := dyadicVec 0 1 f k; let vg := dyadicVec 0 1 g k
  have hpt : ∀ (h : ℝ → ℝ) i, dyadicVec 0 1 h k i = h (z i) := fun h i ↦ by
    dsimp [z, dyadicPt]; rw [dyadicVec_apply]
  have hend : ∀ {h : ℝ → ℝ}, Function.Periodic h 1 →
      dyadicVec 0 1 h k 0 = dyadicVec 0 1 h k (Fin.last (2 ^ k)) := fun hh_per ↦ by
    rw [hpt, hpt, hz0, hzn]; have h0 := hh_per 0; rw [zero_add] at h0; exact h0.symm
  have hvf_end : vf 0 = vf (Fin.last (2 ^ k)) := hend hf_per
  have hvg_end : vg 0 = vg (Fin.last (2 ^ k)) := hend hg_per
  let perPL := periodicPL z
  have hm_f := isBottleneckMatched_circleSublevelDiagram_coarse hf_per hf_cont
    (periodicPL_periodic z vf) (continuous_periodicPL hz hz0 hzn hvf_end)
    (modulusSeq_nonneg zero_le_one hf_cont.continuousOn k)
    fun x ↦ by rw [← periodic_fract_eq hf_per x, abs_sub_comm]
               exact plInterp_dyadic_sub_le zero_lt_one hf_cont.continuousOn k (fract_mem_Icc x)
  have hm_g := isBottleneckMatched_circleSublevelDiagram_coarse
    (periodicPL_periodic z vg) (continuous_periodicPL hz hz0 hzn hvg_end) hg_per hg_cont
    (modulusSeq_nonneg zero_le_one hg_cont.continuousOn k)
    fun x ↦ by rw [← periodic_fract_eq hg_per x]
               exact plInterp_dyadic_sub_le zero_lt_one hg_cont.continuousOn k (fract_mem_Icc x)
  -- Step 2: Partition [0, 1] along the linear homotopy so each subinterval fixes a maximizer.
  obtain ⟨K, s, hs0, hsK, hs_strict, hstep⟩ := exists_homotopy_step_common_sort vf vg
  let vt (t : ℝ) (i : Fin (2 ^ k + 1)) := (1 - t) * vf i + t * vg i
  have hvt_end : ∀ t, vt t 0 = vt t (Fin.last (2 ^ k)) := fun t ↦ by
    dsimp [vt]; rw [hvf_end, hvg_end]
  have hfg_diff : ∀ x, |perPL vf x - perPL vg x| ≤ δ := fun x ↦ by
    dsimp [perPL, periodicPL]; rw [← plInterp_sub]
    have hxI : Int.fract x ∈ Set.Icc (z 0) (z (Fin.last (2 ^ k))) := by
      rw [hz0, hzn]; exact fract_mem_Icc x
    exact abs_le.mpr (plInterp_bdd_of_mem_Icc hz hxI fun i ↦ by
      dsimp [vf, vg]; rw [hpt f, hpt g]; exact abs_le.mp (hfg (z i)))
  -- Step 3: Telescope interval bottleneck stability across subintervals and combine bounds.
  have hind : ∀ q : ℕ, (hq : q ≤ K) →
      IsBottleneckMatched (circleSublevelDiagram (perPL (vt (s 0))))
        (circleSublevelDiagram (perPL (vt (s ⟨q, Nat.lt_succ_of_le hq⟩))))
        ((s ⟨q, Nat.lt_succ_of_le hq⟩ - s 0) * δ) := by
    intro q; induction q with
    | zero =>
      intro _
      rw [show (⟨0, Nat.succ_pos K⟩ : Fin (K + 1)) = 0 from rfl, sub_self, zero_mul]
      exact IsBottleneckMatched.refl _
    | succ q ih =>
      intro hq; let idx : Fin K := ⟨q, Nat.lt_of_succ_le hq⟩
      obtain ⟨σ, hσ1, hσ2⟩ := hstep idx; let t₁ := s idx.castSucc; let t₂ := s idx.succ
      have ht_le := hs_strict.monotone (Fin.castSucc_le_succ idx)
      let imax := σ (Fin.last (2 ^ k)); let xmax := z imax
      have hxI : xmax ∈ Set.Icc (0 : ℝ) 1 := ⟨hz0 ▸ hz.monotone (Fin.zero_le _),
        hzn ▸ hz.monotone (Fin.le_last _)⟩
      have hmax_at : ∀ t, Monotone (vt t ∘ σ) → ∀ x, perPL (vt t) x ≤ perPL (vt t) xmax :=
        fun t hmono x ↦ by
          rw [show perPL (vt t) xmax = vt t imax from by
            dsimp [perPL]; rw [periodicPL_eqOn_Icc hz hz0 hzn (hvt_end t) hxI]
            exact plInterp_apply_vertex hz imax]
          exact (periodicPL_bdd hz hz0 hzn (m := vt t (σ 0)) (M := vt t imax) (fun i ↦
            ⟨by simpa using hmono (Fin.zero_le (σ.symm i)),
              by simpa [imax] using hmono (Fin.le_last (σ.symm i))⟩) x).2
      have hstep_m : IsBottleneckMatched (circleSublevelDiagram (perPL (vt t₁)))
          (circleSublevelDiagram (perPL (vt t₂))) ((t₂ - t₁) * δ) := by
        rw [circleSublevelDiagram_eq_sublevelDiagram_of_forall_le
            (periodicPL_periodic z (vt t₁)) (continuous_periodicPL hz hz0 hzn (hvt_end t₁))
            (hmax_at t₁ hσ1),
          circleSublevelDiagram_eq_sublevelDiagram_of_forall_le
            (periodicPL_periodic z (vt t₂)) (continuous_periodicPL hz hz0 hzn (hvt_end t₂))
            (hmax_at t₂ hσ2)]
        refine isBottleneckMatched_sublevelDiagram (by linarith)
          (continuous_periodicPL hz hz0 hzn (hvt_end t₁)).continuousOn
          (continuous_periodicPL hz hz0 hzn (hvt_end t₂)).continuousOn
          (mul_nonneg (sub_nonneg.mpr ht_le) hδ) fun x _ ↦ ?_
        have hlin : perPL (vt t₁) x - perPL (vt t₂) x = (t₂ - t₁) * (perPL vf x - perPL vg x) := by
          dsimp [perPL, periodicPL, vt]; rw [plInterp_affine_val, plInterp_affine_val]; ring
        rw [hlin, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht_le)]
        exact mul_le_mul_of_nonneg_left (hfg_diff x) (sub_nonneg.mpr ht_le)
      exact (show (t₁ - s 0) * δ + (t₂ - t₁) * δ = (t₂ - s 0) * δ by ring) ▸
        (ih (Nat.le_of_succ_le hq)).trans hstep_m
  have htop := hind K le_rfl
  rw [show (⟨K, Nat.lt_succ_of_le le_rfl⟩ : Fin (K + 1)) = Fin.last K from rfl, hs0, hsK, sub_zero,
    one_mul, show vt 0 = vf by ext i; simp [vt], show vt 1 = vg by ext i; simp [vt]] at htop
  exact (hm_f.trans htop).trans hm_g

private lemma periodic_image_Icc_eq_range {f : ℝ → ℝ} (hf : Function.Periodic f 1) (a : ℝ) :
    f '' Set.Icc a (a + 1) = Set.range f := by
  refine Set.Subset.antisymm (Set.image_subset_range f _) ?_; rintro _ ⟨x, rfl⟩
  refine ⟨x - (⌊x - a⌋ : ℝ), ⟨by linarith [Int.floor_le (x - a)],
    by linarith [Int.lt_floor_add_one (x - a)]⟩, ?_⟩
  have hs := hf.sub_int_mul_eq (x := x) ⌊x - a⌋; rwa [mul_one] at hs

/-- Every point $(b_*, d_*)$ in `(circleSublevelDiagram f).supp` lies within
$[\inf_{\mathbb{R}} f, \sup_{\mathbb{R}} f]$. -/
theorem supp_circleSublevelDiagram_subset_Icc {f : ℝ → ℝ} (hf_per : Function.Periodic f 1)
    (hf_cont : Continuous f) {p : ℝ × ℝ} (hp : p ∈ (circleSublevelDiagram f).supp) :
    sInf (Set.range f) ≤ p.1 ∧ p.2 ≤ sSup (Set.range f) := by
  obtain ⟨x₀, _, hx₀⟩ := exists_forall_le_of_periodic hf_per hf_cont
  rw [circleSublevelDiagram_eq_sublevelDiagram_of_forall_le hf_per hf_cont hx₀] at hp
  rw [← periodic_image_Icc_eq_range hf_per x₀]
  exact supp_sublevelDiagram_subset_Icc (by linarith) hf_cont.continuousOn hp

/-- Whenever $\inf_{\mathbb{R}} f < \sup_{\mathbb{R}} f$, the global extremum pair
$(\inf_{\mathbb{R}} f, \sup_{\mathbb{R}} f)$ belongs to `(circleSublevelDiagram f).supp`. -/
theorem min_max_mem_supp_circleSublevelDiagram {f : ℝ → ℝ} (hf_per : Function.Periodic f 1)
    (hf_cont : Continuous f) (hlt : sInf (Set.range f) < sSup (Set.range f)) :
    (sInf (Set.range f), sSup (Set.range f)) ∈ (circleSublevelDiagram f).supp := by
  obtain ⟨x₀, _, hx₀⟩ := exists_forall_le_of_periodic hf_per hf_cont
  rw [circleSublevelDiagram_eq_sublevelDiagram_of_forall_le hf_per hf_cont hx₀,
    ← periodic_image_Icc_eq_range hf_per x₀]
  rw [← periodic_image_Icc_eq_range hf_per x₀] at hlt
  exact min_max_mem_supp_sublevelDiagram (by linarith) hf_cont.continuousOn hlt

private lemma exists_sorted_slot_equiv {D : LocallyFiniteDiagram} (hfin : D.supp.Finite)
    {b₀ d₀ : ℝ} (hp₀ : (b₀, d₀) ∈ D.supp) (hbnd : ∀ p ∈ D.supp, b₀ ≤ p.1 ∧ p.2 ≤ d₀) :
    ∃ (K : ℕ) (e : Fin (K + 1) ≃ D.Slot),
      D.point (e 0) = (b₀, d₀) ∧
      Monotone (fun k ↦ (D.point (e k)).1) ∧
      (∀ k, (D.point (e k)).2 ≤ (D.point (e 0)).2) := by
  classical
  have hslot_fin : Finite D.Slot := by
    let eSlot : D.Slot ≃ Σ p : hfin.toFinset, Fin (D.mult p.val) :=
      { toFun := fun ⟨p, k⟩ ↦ ⟨⟨p, hfin.mem_toFinset.mpr (Fin.pos k)⟩, k⟩
        invFun := fun ⟨⟨p, _⟩, k⟩ ↦ ⟨p, k⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    exact Finite.of_equiv _ eSlot.symm
  let instFintype : Fintype D.Slot := Fintype.ofFinite D.Slot
  let x₀ : D.Slot := ⟨(b₀, d₀), ⟨0, hp₀⟩⟩
  have hcard_pos : 0 < Fintype.card D.Slot := Fintype.card_pos_iff.mpr ⟨x₀⟩
  let K : ℕ := Fintype.card D.Slot - 1
  have hcard_eq : Fintype.card D.Slot = K + 1 := by omega
  let e₀ : Fin (K + 1) ≃ D.Slot := (Fintype.equivFinOfCardEq hcard_eq).symm
  let σ := Tuple.sort fun k ↦ (D.point (e₀ k)).1
  let k₀ := σ.symm (e₀.symm x₀)
  let e : Fin (K + 1) ≃ D.Slot := (Equiv.swap 0 k₀).trans (σ.trans e₀)
  have he0 : D.point (e 0) = (b₀, d₀) := by
    change D.point (e₀ (σ (Equiv.swap 0 k₀ 0))) = (b₀, d₀)
    rw [Equiv.swap_apply_left]; dsimp [k₀]
    rw [σ.apply_symm_apply, e₀.apply_symm_apply]
  have hσ0_b : (D.point (e₀ (σ 0))).1 = b₀ := le_antisymm
    (by
      have h := Tuple.monotone_sort (fun k ↦ (D.point (e₀ k)).1) (Fin.zero_le k₀)
      have hpt : (D.point (e₀ (σ k₀))).1 = b₀ := by
        dsimp [k₀]; rw [σ.apply_symm_apply, e₀.apply_symm_apply]
      rw [← hpt]; exact h)
    (hbnd _ (D.point_mem_supp (e₀ (σ 0)))).1
  have h_pt1 : ∀ k, (D.point (e k)).1 = (D.point (e₀ (σ k))).1 := fun k ↦ by
    by_cases hk1 : k = 0
    · subst hk1; rw [he0]; exact hσ0_b.symm
    · by_cases hk2 : k = k₀
      · subst hk2; change (D.point (e₀ (σ (Equiv.swap 0 k₀ k₀)))).1 = (D.point (e₀ (σ k₀))).1
        rw [Equiv.swap_apply_right, hσ0_b]
        dsimp [k₀]; rw [σ.apply_symm_apply, e₀.apply_symm_apply]
      · change (D.point (e₀ (σ (Equiv.swap 0 k₀ k)))).1 = (D.point (e₀ (σ k))).1
        rw [Equiv.swap_apply_of_ne_of_ne hk1 hk2]
  refine ⟨K, e, he0, fun a b hab ↦ ?_, fun k ↦ ?_⟩
  · change (D.point (e a)).1 ≤ (D.point (e b)).1
    rw [h_pt1 a, h_pt1 b]; exact Tuple.monotone_sort (fun k ↦ (D.point (e₀ k)).1) hab
  · rw [he0]; exact (hbnd _ (D.point_mem_supp (e k))).2

/-- **Periodic realizability**: every finite-support persistence diagram $D$ containing a global
extremum pair $(b_0, d_0) \in \mathrm{supp}(D)$ is realized simultaneously as
`sublevelDiagram 0 1 f` and `circleSublevelDiagram f` for a continuous $1$-periodic piecewise
linear function $f : \mathbb{R} \to [b_0, d_0]$ with finitely many local extrema on $[0, 1]$ and
$f(0) = f(1) = d_0$. -/
theorem exists_periodic_realizing_diagram {D : LocallyFiniteDiagram} (hfin : D.supp.Finite)
    {b₀ d₀ : ℝ} (hp₀ : (b₀, d₀) ∈ D.supp) (hbnd : ∀ p ∈ D.supp, b₀ ≤ p.1 ∧ p.2 ≤ d₀) :
    ∃ f : ℝ → ℝ, Function.Periodic f 1 ∧ Continuous f ∧
      {x ∈ Set.Icc 0 1 | IsLocalMinOn f (Set.Icc 0 1) x ∨ IsLocalMaxOn f (Set.Icc 0 1) x}.Finite ∧
      f 0 = d₀ ∧ f 1 = d₀ ∧ (∀ x, b₀ ≤ f x ∧ f x ≤ d₀) ∧
      sublevelDiagram 0 1 f = D ∧ circleSublevelDiagram f = D := by
  classical
  -- Step 1: Enumerate D.Slot by non-decreasing birth coordinate with (b₀, d₀) first.
  obtain ⟨K, e, he0, h_mono, h_max⟩ := exists_sorted_slot_equiv hfin hp₀ hbnd
  -- Step 2: Build the alternating sawtooth sequence v with strictly distinct adjacent heights.
  let M := 2 * (K + 1); have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  let v : Fin (M + 1) → ℝ := fun i ↦
    if htop : i.val = M then d₀
    else if i.val % 2 = 0 then (D.point (e ⟨i.val / 2, by have := i.isLt; omega⟩)).2
    else (D.point (e ⟨i.val / 2, by have := i.isLt; omega⟩)).1
  have hv_even : ∀ k : Fin (K + 1), v ⟨2 * k.val, by omega⟩ = (D.point (e k)).2 := fun k ↦ by
    dsimp [v]; split_ifs with htop hmod
    · omega
    · have : (⟨2 * k.val / 2, by omega⟩ : Fin (K + 1)) = k := Fin.ext (by dsimp; omega)
      rw [this]
    · exfalso; exact hmod (by omega)
  have hv_odd : ∀ k : Fin (K + 1), v ⟨2 * k.val + 1, by omega⟩ = (D.point (e k)).1 := fun k ↦ by
    dsimp [v]; split_ifs with htop hmod
    · omega
    · exfalso; exact absurd hmod (by omega)
    · have : (⟨(2 * k.val + 1) / 2, by omega⟩ : Fin (K + 1)) = k := Fin.ext (by dsimp; omega)
      rw [this]
  have hv_last : v (Fin.last M) = d₀ := by
    dsimp [v, Fin.last]; exact dite_eq_left_iff.mpr fun htop ↦ (htop rfl).elim
  have hv0 : v 0 = d₀ := by
    have h0 := hv_even 0; rw [he0] at h0; exact h0
  have hv_bdd : ∀ i, b₀ ≤ v i ∧ v i ≤ d₀ := fun i ↦ by
    by_cases htop : i.val = M
    · rw [show i = Fin.last M from Fin.ext htop, hv_last]
      exact ⟨(D.lt_of_mem_supp hp₀).le, le_rfl⟩
    · let k : Fin (K + 1) := ⟨i.val / 2, by have := i.isLt; omega⟩
      obtain ⟨hb, hd⟩ := hbnd _ (D.point_mem_supp (e k))
      have hlt := D.point_fst_lt_snd (e k)
      rcases Nat.mod_two_eq_zero_or_one i.val with hm | hm
      · rw [show i = ⟨2 * k.val, by omega⟩ from Fin.ext (by dsimp [k]; omega), hv_even]
        exact ⟨hb.trans hlt.le, hd⟩
      · rw [show i = ⟨2 * k.val + 1, by omega⟩ from Fin.ext (by dsimp [k]; omega), hv_odd]
        exact ⟨hb, hlt.le.trans hd⟩
  have hv_grid : gridDiagram v = D := gridDiagram_alternating_eq e h_mono h_max hv_even hv_odd
    (by rw [show (⟨2 * (K + 1), by omega⟩ : Fin (M + 1)) = Fin.last M from rfl, hv_last, he0])
  have hv_ne : ∀ j : Fin M, v j.castSucc ≠ v j.succ := fun j ↦ by
    have hjm : j.val < 2 * (K + 1) := j.isLt
    let k : Fin (K + 1) := ⟨j.val / 2, by omega⟩
    have hk_eq : k.val = j.val / 2 := rfl
    rcases Nat.mod_two_eq_zero_or_one j.val with hm | hm
    · have h1 : j.castSucc = ⟨2 * k.val, by omega⟩ := Fin.ext (by dsimp [Fin.castSucc]; omega)
      have h2 : j.succ = ⟨2 * k.val + 1, by omega⟩ := Fin.ext (by dsimp [Fin.succ]; omega)
      rw [h1, h2, hv_even, hv_odd]; exact (D.point_fst_lt_snd (e k)).ne'
    · have h1 : j.castSucc = ⟨2 * k.val + 1, by omega⟩ := Fin.ext (by dsimp [Fin.castSucc]; omega)
      rw [h1, hv_odd]
      by_cases htop : j.val + 1 = M
      · rw [show j.succ = Fin.last M from Fin.ext htop, hv_last]
        exact ((D.point_fst_lt_snd (e k)).trans_le (hbnd _ (D.point_mem_supp (e k))).2).ne
      · let k' : Fin (K + 1) := ⟨k.val + 1, by omega⟩
        have h2 : j.succ = ⟨2 * k'.val, by omega⟩ := Fin.ext (by dsimp [k', Fin.succ]; omega)
        rw [h2, hv_even]
        exact ((h_mono (Fin.mk_le_mk.mpr (Nat.le_succ k.val))).trans_lt
          (D.point_fst_lt_snd (e k'))).ne
  -- Step 3: Interpolate v uniformly on [0, 1], extend 1-periodically, and verify properties.
  let z : Fin (M + 1) → ℝ := fun i ↦ (i.val : ℝ) / (M : ℝ)
  have hz0 : z 0 = 0 := by simp [z]
  have hzn : z (Fin.last M) = 1 := by dsimp [z, Fin.last]; exact div_self hM_pos.ne'
  have hz : StrictMono z := fun i j hij ↦ div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hM_pos
  let F := plInterp z v; let f := periodicPL z v
  have hF0 : F 0 = d₀ := by dsimp [F]; rw [← hz0, plInterp_apply_vertex hz 0, hv0]
  have hF1 : F 1 = d₀ := by dsimp [F]; rw [← hzn, plInterp_apply_vertex hz (Fin.last M), hv_last]
  have hvend : v 0 = v (Fin.last M) := hv0.trans hv_last.symm
  have hf_per : Function.Periodic f 1 := periodicPL_periodic z v
  have hf_Icc : Set.EqOn f F (Set.Icc 0 1) := periodicPL_eqOn_Icc hz hz0 hzn hvend
  have hf_cont : Continuous f := continuous_periodicPL hz hz0 hzn hvend
  have hf0 : f 0 = d₀ := by rw [hf_Icc ⟨le_rfl, zero_le_one⟩, hF0]
  have hf_bdd : ∀ x, b₀ ≤ f x ∧ f x ≤ d₀ := periodicPL_bdd hz hz0 hzn hv_bdd
  have hf_sub : sublevelDiagram 0 1 f = D := by
    rw [sublevelDiagram_congr hf_Icc, sublevelDiagram_eq_gridDiagram_of_piecewiseMonotone
      zero_le_one (continuous_plInterp hz).continuousOn hz0 hzn hz.monotone
      (plInterp_seg_monotone_or_antitone hz),
      show (fun j ↦ F (z j)) = v by ext j; exact plInterp_apply_vertex hz j, hv_grid]
  have hfin_F := finite_localExtrema_of_strictMono_partition hz0 hzn hz fun j ↦
    plInterp_strictMono_or_strictAnti hz j (hv_ne j)
  refine ⟨f, hf_per, hf_cont, hfin_F.subset fun x ⟨hx, hextr⟩ ↦ ⟨hx, ?_⟩, hf0,
    by rw [hf_Icc ⟨zero_le_one, le_rfl⟩, hF1], hf_bdd, hf_sub,
    by rw [circleSublevelDiagram_eq_sublevelDiagram_zero_one hf_per hf_cont
      fun x _ ↦ hf0 ▸ (hf_bdd x).2, hf_sub]⟩
  rcases hextr with hmin | hmax
  · exact Or.inl (eventually_nhdsWithin_iff.mpr ((eventually_nhdsWithin_iff.mp hmin).mono
      fun y hy hyS ↦ by change F x ≤ F y; rw [← hf_Icc hx, ← hf_Icc hyS]; exact hy hyS))
  · exact Or.inr (eventually_nhdsWithin_iff.mpr ((eventually_nhdsWithin_iff.mp hmax).mono
      fun y hy hyS ↦ by change F y ≤ F x; rw [← hf_Icc hx, ← hf_Icc hyS]; exact hy hyS))

end AlgebraicTopology
