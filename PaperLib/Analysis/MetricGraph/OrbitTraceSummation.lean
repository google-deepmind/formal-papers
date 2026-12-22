module

public import PaperLib.Analysis.MetricGraph.ScatteringMatrix

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Orbit Edge Multiplicities, Trace Expansions, and Discrete Fourier Bounds

This module establishes the combinatorial and harmonic-analytic bridge between powers of the
diagonal-scattering operator `G.diagProp z * G.scatteringMatrix` and periodic orbits on a compact
rayless metric multigraph `G : MetricGraph V BEdge Empty`:

1. Edge-multiplicity vectors `MetricGraph.ClosedStepList.edgeMult`,
   `MetricGraph.PeriodicOrbit.edgeMult`, grouped length `MetricGraph.orbitMultLen`, and grouped
   weight `MetricGraph.orbitMultWeight`.
2. Exact trace expansion `MetricGraph.trace_lengthDiag_mul_diagProp_scatteringMatrix_pow` equating
   `Tr(L_D * (D(z) * S)^{m+1})` to the sum over periodic orbits of step count `m + 1`.
3. Uniform discrete Fourier bound `MetricGraph.abs_orbitMultWeight_le_two_mul_totalLen`, showing
   `|G.orbitMultWeight α| ≤ 2 * G.totalLen` for every multiplicity vector `α : BEdge → ℕ`.

## Main declarations

- `MetricGraph.ClosedStepList.edgeMult`, `MetricGraph.PeriodicOrbit.edgeMult`,
  `MetricGraph.PeriodicOrbit.sum_edgeMult`, `MetricGraph.orbitLength_eq_sum_edgeMult`,
  `MetricGraph.orbitMultLen`, `MetricGraph.orbitMultWeight`
- `MetricGraph.trace_lengthDiag_mul_diagProp_scatteringMatrix_pow`
- `MetricGraph.abs_orbitMultWeight_le_two_mul_totalLen`

## References

* Corentin Léna, Andrea Serio, *Concrete method for recovering the Euler characteristic of
  quantum graphs*, arXiv:2002.02911 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace MetricGraph

open Complex Finset Matrix
open scoped BigOperators Matrix Matrix.Norms.L2Operator

section EdgeMultiplicityAndTrace

variable {V BEdge : Type*}

/-- Edge multiplicity vector `BEdge → ℕ` counting how many times a closed step list traverses each
bounded edge (in either direction). -/
def ClosedStepList.edgeMult [DecidableEq BEdge] {G : MetricGraph V BEdge Empty}
    (c : G.ClosedStepList) (e : BEdge) : ℕ :=
  c.steps.countP (fun s ↦ decide (s.1 = e))

lemma ClosedStepList.edgeMult_def [DecidableEq BEdge] {G : MetricGraph V BEdge Empty}
    (c : G.ClosedStepList) (e : BEdge) :
    c.edgeMult e = c.steps.countP (fun s ↦ decide (s.1 = e)) := by rfl

lemma ClosedStepList.edgeMult_rotate [DecidableEq BEdge] {G : MetricGraph V BEdge Empty}
    (c : G.ClosedStepList) (n : ℕ) (e : BEdge) :
    (c.rotate n).edgeMult e = c.edgeMult e := by
  rw [ClosedStepList.edgeMult_def, ClosedStepList.edgeMult_def, ClosedStepList.rotate_steps]
  exact (PeriodicOrbit.mk_eq_mk_iff.mp (PeriodicOrbit.mk_rotate c n)).perm.countP_eq _

lemma ClosedStepList.sum_edgeMult [DecidableEq BEdge] [Fintype BEdge]
    {G : MetricGraph V BEdge Empty} (c : G.ClosedStepList) :
    ∑ e : BEdge, c.edgeMult e = c.stepCount := by
  rw [ClosedStepList.stepCount_def]
  simp_rw [ClosedStepList.edgeMult_def]
  have hcount (l : List (BEdge × Bool)) :
      ∑ e : BEdge, l.countP (fun s ↦ decide (s.1 = e)) = l.length := by
    induction l with
    | nil => simp
    | cons a tl ih =>
      simp only [List.countP_cons, List.length_cons, Finset.sum_add_distrib, ih]
      congr 1
      have h1 : (fun e : BEdge ↦ if decide (a.1 = e) = true then 1 else 0) =
          fun e : BEdge ↦ if e = a.1 then 1 else 0 := by
        ext e; split_ifs with h1 h2 <;> simp_all [eq_comm]
      simp_rw [h1]
      simp
  exact hcount c.steps

/-- Edge multiplicity vector `BEdge → ℕ` of a periodic orbit `p`. -/
def PeriodicOrbit.edgeMult [DecidableEq BEdge] {G : MetricGraph V BEdge Empty}
    (p : G.PeriodicOrbit) (e : BEdge) : ℕ :=
  Quotient.liftOn p (fun c ↦ c.edgeMult e) fun _ _ h ↦ h.perm.countP_eq _

@[simp]
lemma PeriodicOrbit.edgeMult_mk [DecidableEq BEdge] {G : MetricGraph V BEdge Empty}
    (c : G.ClosedStepList) (e : BEdge) :
    (PeriodicOrbit.mk c).edgeMult e = c.edgeMult e := by rfl

theorem PeriodicOrbit.sum_edgeMult [DecidableEq BEdge] [Fintype BEdge]
    {G : MetricGraph V BEdge Empty} (p : G.PeriodicOrbit) :
    ∑ e : BEdge, p.edgeMult e = G.orbitStepCount p := by
  induction p with | h c => exact c.sum_edgeMult

/-- Total metric length determined by an edge-multiplicity vector `α : BEdge → ℕ`. -/
noncomputable def orbitMultLen [Fintype BEdge] (G : MetricGraph V BEdge Empty)
    (α : BEdge → ℕ) : ℝ :=
  ∑ e : BEdge, (α e : ℝ) * G.edgeLen e

lemma orbitMultLen_def [Fintype BEdge] (G : MetricGraph V BEdge Empty) (α : BEdge → ℕ) :
    G.orbitMultLen α = ∑ e : BEdge, (α e : ℝ) * G.edgeLen e := by rfl

lemma orbitMultLen_nonneg [Fintype BEdge] (G : MetricGraph V BEdge Empty) (α : BEdge → ℕ) :
    0 ≤ G.orbitMultLen α :=
  Finset.sum_nonneg fun e _ ↦ mul_nonneg (Nat.cast_nonneg _) (G.edgeLen_pos e).le

lemma orbitMultLen_pos_of_ne_zero [Fintype BEdge] (G : MetricGraph V BEdge Empty)
    {α : BEdge → ℕ} (hα : α ≠ 0) : 0 < G.orbitMultLen α := by
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : BEdge, α e₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hα (funext h)
  have hterm : 0 < (α e₀ : ℝ) * G.edgeLen e₀ :=
    mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero he₀)) (G.edgeLen_pos e₀)
  rw [orbitMultLen_def]
  refine lt_of_lt_of_le hterm (Finset.single_le_sum
    (f := fun e : BEdge ↦ (α e : ℝ) * G.edgeLen e)
    (fun e _ ↦ mul_nonneg (Nat.cast_nonneg _) (G.edgeLen_pos e).le) (Finset.mem_univ e₀))

private lemma ClosedStepList.length_eq_sum_edgeMult [DecidableEq BEdge] [Fintype BEdge]
    {G : MetricGraph V BEdge Empty} (c : G.ClosedStepList) :
    c.length = ∑ e : BEdge, (c.edgeMult e : ℝ) * G.edgeLen e := by
  rw [ClosedStepList.length_def]
  simp_rw [ClosedStepList.edgeMult_def]
  have hsum (l : List (BEdge × Bool)) :
      (l.map (fun s ↦ G.edgeLen s.1)).sum =
        ∑ e : BEdge, (l.countP (fun s ↦ decide (s.1 = e)) : ℝ) * G.edgeLen e := by
    induction l with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
      have hsplit : (∑ e : BEdge,
          (((tl.countP (fun s ↦ decide (s.1 = e)) +
            if decide (a.1 = e) then 1 else 0 : ℕ) : ℝ) * G.edgeLen e)) =
          (∑ e : BEdge, (tl.countP (fun s ↦ decide (s.1 = e)) : ℝ) * G.edgeLen e) +
            ∑ e : BEdge, (if a.1 = e then (1 : ℝ) else 0) * G.edgeLen e := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        push_cast
        by_cases hae : a.1 = e
        · simp [hae]; ring
        · simp [hae]
      rw [hsplit]
      have ha : (∑ e : BEdge, (if a.1 = e then (1 : ℝ) else 0) * G.edgeLen e) =
          G.edgeLen a.1 := by
        rw [Finset.sum_eq_single a.1 (fun e _ he ↦ by simp [he.symm]) (fun h ↦ by simp at h)]
        simp
      rw [ha]; ring
  exact hsum c.steps

/-- Metric length of a periodic orbit expressed in terms of its edge multiplicities:
`G.orbitLength p = G.orbitMultLen (p.edgeMult)`. -/
theorem orbitLength_eq_sum_edgeMult [DecidableEq BEdge] [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) (p : G.PeriodicOrbit) :
    G.orbitLength p = ∑ e : BEdge, (p.edgeMult e : ℝ) * G.edgeLen e := by
  induction p with | h c => exact c.length_eq_sum_edgeMult

lemma orbitLength_eq_orbitMultLen [DecidableEq BEdge] [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) (p : G.PeriodicOrbit) :
    G.orbitLength p = G.orbitMultLen p.edgeMult := by
  rw [G.orbitLength_eq_sum_edgeMult p, orbitMultLen_def]

lemma finite_closedStepList_stepCount [Finite BEdge]
    (G : MetricGraph V BEdge Empty) (n : ℕ) :
    Finite { c : G.ClosedStepList // c.stepCount = n } := by
  let f : { c : G.ClosedStepList // c.stepCount = n } → (Fin n → BEdge × Bool) :=
    fun c j ↦ c.val.steps[j.val]'(by rw [← ClosedStepList.stepCount_def, c.property]; exact j.isLt)
  refine Finite.of_injective f fun a b h ↦ Subtype.ext ?_
  ext1
  refine List.ext_getElem (by
      rw [← ClosedStepList.stepCount_def, ← ClosedStepList.stepCount_def, a.property, b.property])
    fun i hi1 _ ↦ ?_
  have hi : i < n := by rw [← ClosedStepList.stepCount_def, a.property] at hi1; exact hi1
  exact congrFun h ⟨i, hi⟩

lemma finite_periodicOrbit_stepCount [Finite BEdge]
    (G : MetricGraph V BEdge Empty) (n : ℕ) :
    Finite { p : G.PeriodicOrbit // G.orbitStepCount p = n } := by
  have := G.finite_closedStepList_stepCount n
  let g : { c : G.ClosedStepList // c.stepCount = n } →
      { p : G.PeriodicOrbit // G.orbitStepCount p = n } :=
    fun c ↦ ⟨PeriodicOrbit.mk c.val, by rw [orbitStepCount_mk, c.property]⟩
  refine Finite.of_surjective g fun ⟨p, hp⟩ ↦ ?_
  obtain ⟨c, hc⟩ : ∃ c : G.ClosedStepList, PeriodicOrbit.mk c = p := by
    induction p using PeriodicOrbit.ind with | h c => exact ⟨c, rfl⟩
  refine ⟨⟨c, by rw [← orbitStepCount_mk, hc, hp]⟩, Subtype.ext hc⟩

lemma finite_periodicOrbit_edgeMult_eq [Finite BEdge] [DecidableEq BEdge]
    (G : MetricGraph V BEdge Empty) (α : BEdge → ℕ) :
    Finite { p : G.PeriodicOrbit // p.edgeMult = α } := by
  let _ : Fintype BEdge := Fintype.ofFinite BEdge
  let R : ℝ := ∑ e : BEdge, (α e : ℝ) * G.edgeLen e
  have hfin := G.finite_periodicOrbit_length_le R
  let f : { p : G.PeriodicOrbit // p.edgeMult = α } →
      { p : G.PeriodicOrbit // G.orbitLength p ≤ R } := fun p ↦
    ⟨p.val, by rw [G.orbitLength_eq_sum_edgeMult p.val, p.property]⟩
  exact Finite.of_injective f fun a b h ↦
    Subtype.ext (congrArg (fun x : { p : G.PeriodicOrbit // G.orbitLength p ≤ R } ↦ x.val) h)

/-- Sum of `G.primLength p * G.scatteringWeight p` over all periodic orbits `p` with fixed
edge-multiplicity vector `α : BEdge → ℕ`. -/
noncomputable def orbitMultWeight [Fintype BEdge] [DecidableEq BEdge]
    (G : MetricGraph V BEdge Empty) (α : BEdge → ℕ) : ℝ :=
  let _ : Fintype { p : G.PeriodicOrbit // p.edgeMult = α } :=
    @Fintype.ofFinite _ (G.finite_periodicOrbit_edgeMult_eq α)
  ∑ p : { p : G.PeriodicOrbit // p.edgeMult = α },
    G.primLength p.val * G.scatteringWeight p.val

lemma orbitMultWeight_def [Fintype BEdge] [DecidableEq BEdge]
    (G : MetricGraph V BEdge Empty) (α : BEdge → ℕ) :
    G.orbitMultWeight α =
      let _ : Fintype { p : G.PeriodicOrbit // p.edgeMult = α } :=
        @Fintype.ofFinite _ (G.finite_periodicOrbit_edgeMult_eq α)
      ∑ p : { p : G.PeriodicOrbit // p.edgeMult = α },
        G.primLength p.val * G.scatteringWeight p.val := by rfl

lemma orbitMultWeight_zero [Fintype BEdge] [DecidableEq BEdge] (G : MetricGraph V BEdge Empty) :
    G.orbitMultWeight 0 = 0 := by
  classical
  have hemp : IsEmpty { p : G.PeriodicOrbit // p.edgeMult = 0 } :=
    ⟨fun p ↦ by
      have hsum := p.val.sum_edgeMult
      rw [p.property] at hsum
      simp only [Pi.zero_apply, Finset.sum_const_zero] at hsum
      exact (G.orbitStepCount_pos p.val).ne hsum⟩
  let _ : Fintype { p : G.PeriodicOrbit // p.edgeMult = 0 } :=
    @Fintype.ofFinite _ (G.finite_periodicOrbit_edgeMult_eq 0)
  rw [orbitMultWeight_def]
  convert Fintype.sum_empty (f := fun p : { p : G.PeriodicOrbit // p.edgeMult = 0 } ↦
    G.primLength p.val * G.scatteringWeight p.val)

private lemma list_eq_flatten_replicate_of_rotate_eq {α : Type*} (l : List α) (_hl : l ≠ [])
    {d : ℕ} (hd_pos : 0 < d) (hd_lt : d < l.length) (hrot : l.rotate d = l) :
    ∃ (m : ℕ) (t : List α), 2 ≤ m ∧ t ≠ [] ∧ l = (List.replicate m t).flatten ∧
      (∀ p ∈ t.zip (t.rotate 1), p ∈ l.zip (l.rotate 1)) := by
  let S : Set ℕ := { k : ℕ | 0 < k ∧ l.rotate k = l }
  have hS : ∃ k, k ∈ S := ⟨d, hd_pos, hrot⟩
  classical
  let g := Nat.find hS
  have hg_spec := Nat.find_spec hS
  have hg_pos : 0 < g := hg_spec.1
  have hg_rot : l.rotate g = l := hg_spec.2
  have hg_le : g ≤ d := Nat.find_min' hS ⟨hd_pos, hrot⟩
  have hg_lt : g < l.length := hg_le.trans_lt hd_lt
  have hg_dvd : g ∣ l.length := by
    have hmod : l.rotate (l.length % g) = l := by
      have hr := congrArg l.rotate (Nat.div_add_mod l.length g)
      have hmul : ∀ q : ℕ, l.rotate (g * q) = l := fun q ↦ by
        induction q with
        | zero => simp
        | succ q ih => rw [Nat.mul_succ, ← List.rotate_rotate, ih, hg_rot]
      rwa [← List.rotate_rotate, hmul, List.rotate_length] at hr
    refine Nat.dvd_of_mod_eq_zero (by_contra fun hne ↦ ?_)
    exact (Nat.lt_irrefl g) ((Nat.find_min' hS ⟨Nat.pos_of_ne_zero hne, hmod⟩).trans_lt
      (Nat.mod_lt l.length hg_pos))
  let t := l.take g
  have ht_len : t.length = g := List.length_take_of_le hg_lt.le
  have ht_ne : t ≠ [] := fun h ↦ hg_pos.ne' (by simpa [h] using ht_len.symm)
  let m := l.length / g
  have hm_ge : 2 ≤ m := by
    have hmul : g * m = l.length := Nat.mul_div_cancel' hg_dvd
    nlinarith
  have hcomm : t ++ l.drop g = l.drop g ++ t := by
    rw [List.take_append_drop, ← List.rotate_eq_drop_append_take hg_lt.le, hg_rot]
  have hdrop_len : (l.drop g).length = t.length * (m - 1) := by
    rw [List.length_drop, ht_len, Nat.mul_sub_left_distrib, Nat.mul_one,
      Nat.mul_div_cancel' hg_dvd]
  have heq : ∀ (k : ℕ) (u : List α), t ++ u = u ++ t → u.length = t.length * k →
      u = (List.replicate k t).flatten := by
    intro k
    induction k with
    | zero =>
      intro u _ hu
      rw [Nat.mul_zero, List.length_eq_zero_iff] at hu
      simp [hu]
    | succ k ih =>
      intro u hcu hu
      have htle : t.length ≤ u.length := by rw [hu, Nat.mul_succ]; exact Nat.le_add_left _ _
      have htake_u : u.take t.length = t := by
        have h := congrArg (List.take t.length) hcu
        rw [List.take_left' rfl, List.take_append_of_le_length htle] at h
        exact h.symm
      have hu_eq : u = t ++ u.drop t.length := by
        conv_lhs => rw [← List.take_append_drop t.length u, htake_u]
      have hcu' : t ++ u.drop t.length = u.drop t.length ++ t := by
        have h := hcu; conv_lhs at h => rw [hu_eq]
        conv_rhs at h => rw [hu_eq]
        simp only [List.append_assoc] at h
        exact List.append_cancel_left h
      have hu_len' : (u.drop t.length).length = t.length * k := by
        rw [List.length_drop, hu, Nat.mul_succ, Nat.add_sub_cancel]
      rw [hu_eq, ih _ hcu' hu_len', List.replicate_succ, List.flatten_cons]
  have hdrop_eq := heq (m - 1) (l.drop g) hcomm hdrop_len
  have hl_eq : l = (List.replicate m t).flatten := by
    obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    conv_lhs => rw [← List.take_append_drop g l, hdrop_eq]
    rw [hm', Nat.succ_sub_one, List.replicate_succ, List.flatten_cons]
  refine ⟨m, t, hm_ge, ht_ne, hl_eq, fun p hp ↦ ?_⟩
  rcases List.exists_cons_of_ne_nil ht_ne with ⟨a, ta, hta⟩
  obtain ⟨m'', hm''⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m - 1 ≠ 0)
  have hrep_head : ∃ tb, (List.replicate (m - 1) (a :: ta)).flatten = a :: tb := by
    rw [hm'']
    exact ⟨ta ++ (List.replicate m'' (a :: ta)).flatten, by simp [List.replicate_succ]⟩
  obtain ⟨tb, htb⟩ := hrep_head
  have hl_app : l = (a :: ta) ++ (a :: tb) := by
    rw [hl_eq]
    obtain ⟨m1, hm1⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [hm1, List.replicate_succ, List.flatten_cons, hta]
    rw [hm1, Nat.succ_sub_one] at htb
    rw [htb]
  have hzip_app : l.zip (l.rotate 1) =
      (a :: ta).zip ((a :: ta).rotate 1) ++ (a :: tb).zip ((a :: tb).rotate 1) := by
    rw [hl_app]
    have h1 : ((a :: ta) ++ (a :: tb)).rotate 1 = (ta ++ [a]) ++ (tb ++ [a]) := by
      rw [List.cons_append, List.rotate_cons_succ, List.rotate_zero]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [h1, List.rotate_cons_succ, List.rotate_zero, List.rotate_cons_succ, List.rotate_zero]
    exact List.zip_append (by simp)
  rw [hzip_app, List.mem_append]
  exact Or.inl (hta ▸ hp)

private lemma prim_rotate_ne_self {G : MetricGraph V BEdge Empty} (c : G.ClosedStepList)
    (hprim : G.repetitionCount (PeriodicOrbit.mk c) = 1) {d : ℕ}
    (hd_pos : 0 < d) (hd_lt : d < c.stepCount) :
    c.steps.rotate d ≠ c.steps := by
  intro hrot
  obtain ⟨m, t, hm_ge, ht_ne, hl_eq, hzip⟩ :=
    list_eq_flatten_replicate_of_rotate_eq c.steps c.nonempty hd_pos hd_lt hrot
  let c₀ : G.ClosedStepList :=
    ⟨t, ht_ne, fun p hp ↦ c.isClosed p (hzip p hp)⟩
  have hc_eq : c = c₀.iterate m (by omega) := by
    ext1; exact hl_eq
  have hrep : G.repetitionCount (PeriodicOrbit.mk c) =
      m * G.repetitionCount (PeriodicOrbit.mk c₀) := by
    rw [hc_eq, ← G.orbitIterate_mk c₀ m (by omega), G.repetitionCount_orbitIterate]
  have hpos := G.repetitionCount_pos (PeriodicOrbit.mk c₀)
  rw [hprim] at hrep
  nlinarith

private lemma rotate_mod_stepCount_eq {α : Type*} (l : List α) (n : ℕ) :
    l.rotate n = l.rotate (n % l.length) := by
  by_cases hl : l.length = 0
  · rw [List.length_eq_zero_iff] at hl; simp [hl]
  · conv_lhs => rw [← Nat.div_add_mod n l.length]
    rw [← List.rotate_rotate]
    have hmul : ∀ q : ℕ, l.rotate (l.length * q) = l := fun q ↦ by
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, ← List.rotate_rotate, ih, List.rotate_length]
    rw [hmul]

private lemma flatten_replicate_rotate_one {α : Type*} (u : List α) (m : ℕ) :
    ((List.replicate m u).flatten).rotate 1 = (List.replicate m (u.rotate 1)).flatten := by
  cases u with
  | nil => simp
  | cons a tl =>
    cases m with
    | zero => simp
    | succ m =>
      rw [List.replicate_succ, List.flatten_cons, List.cons_append,
        List.rotate_cons_succ, List.rotate_zero, List.rotate_cons_succ, List.rotate_zero]
      suffices hs : ∀ k : ℕ,
          tl ++ (List.replicate k (a :: tl)).flatten ++ [a] =
            (List.replicate (k + 1) (tl ++ [a])).flatten from hs m
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        calc tl ++ ((a :: tl) ++ (List.replicate k (a :: tl)).flatten) ++ [a]
            = (tl ++ [a]) ++ (tl ++ (List.replicate k (a :: tl)).flatten ++ [a]) := by
              simp [List.append_assoc]
          _ = (tl ++ [a]) ++ (List.replicate (k + 1) (tl ++ [a])).flatten := by rw [ih]
          _ = (List.replicate (k + 2) (tl ++ [a])).flatten := by
              conv_rhs => rw [List.replicate_succ, List.flatten_cons]

private lemma rotate_flatten_replicate {α : Type*} (l : List α) (m k : ℕ) :
    ((List.replicate m l).flatten).rotate k = (List.replicate m (l.rotate k)).flatten := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← List.rotate_rotate, ← List.rotate_rotate, ih, flatten_replicate_rotate_one]

private lemma sum_fin_map_eq_list_sum {α : Type*} (l : List α) (f : α → ℝ) :
    (∑ j : Fin l.length, f (l[j.val])) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    change (∑ j : Fin (tl.length + 1), f ((a :: tl)[j.val])) = f a + (tl.map f).sum
    rw [Fin.sum_univ_succ]
    simp [ih]

private lemma prod_fin_map_eq_list_prod {α M : Type*} [CommMonoid M] (l : List α) (f : α → M) :
    (∏ j : Fin l.length, f (l[j.val])) = (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    change (∏ j : Fin (tl.length + 1), f ((a :: tl)[j.val])) = f a * (tl.map f).prod
    rw [Fin.prod_univ_succ]
    simp [ih]

private lemma sum_fiber_head_edgeLen {G : MetricGraph V BEdge Empty} (p : G.PeriodicOrbit)
    {n : ℕ} (hn : G.orbitStepCount p = n)
    [Fintype { c : G.ClosedStepList // c.stepCount = n ∧ PeriodicOrbit.mk c = p }] :
    (∑ c : { c : G.ClosedStepList // c.stepCount = n ∧ PeriodicOrbit.mk c = p },
      G.edgeLen (c.val.steps.head c.val.nonempty).1) = G.primLength p := by
  classical
  let p₀ := G.takePrim p
  let r := G.repetitionCount p
  have hr : 0 < r := G.repetitionCount_pos p
  obtain ⟨c₀, hc₀_mk⟩ : ∃ c₀ : G.ClosedStepList, PeriodicOrbit.mk c₀ = p₀ := by
    induction p₀ using PeriodicOrbit.ind with | h c => exact ⟨c, rfl⟩
  have hp_eq : p = G.orbitIterate p₀ r hr := (G.orbitIterate_takePrim_repetitionCount p).symm
  let c₁ := c₀.iterate r hr
  have hc₁_mk : PeriodicOrbit.mk c₁ = p := by
    rw [hp_eq, ← hc₀_mk, orbitIterate_mk]
  have hc₁_len : c₁.stepCount = n := by
    rw [← orbitStepCount_mk, hc₁_mk, hn]
  have hprim_c₀ : G.repetitionCount (PeriodicOrbit.mk c₀) = 1 := by
    rw [hc₀_mk]; exact G.repetitionCount_takePrim p
  let n₀ := c₀.stepCount
  have hn₀_pos : 0 < n₀ := c₀.stepCount_pos
  have hfl : c₁.steps.rotate n₀ = c₁.steps := by
    change ((List.replicate r c₀.steps).flatten).rotate c₀.steps.length =
      (List.replicate r c₀.steps).flatten
    rw [rotate_flatten_replicate, List.rotate_length]
  have hrot_per : ∀ j : ℕ, c₁.steps.rotate (j + n₀) = c₁.steps.rotate j := fun j ↦ by
    rw [Nat.add_comm j n₀, ← List.rotate_rotate, hfl]
  have hc₁_rot_inj : ∀ i j : ℕ, i < n₀ → j < n₀ →
      (c₁.rotate i).steps = (c₁.rotate j).steps → i = j := by
    intro i j hi hj heq
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this j i hj hi heq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    let d := j - i
    have hd_pos : 0 < d := by omega
    have hd_lt : d < n₀ := by omega
    have hrot_c1 : c₁.steps.rotate d = c₁.steps := by
      have h := congrArg (fun l : List (BEdge × Bool) ↦ l.rotate (c₁.steps.length - i)) heq
      rw [ClosedStepList.rotate_steps, ClosedStepList.rotate_steps, List.rotate_rotate,
        List.rotate_rotate] at h
      have hle_i : i ≤ c₁.steps.length := by
        have hmul : c₁.steps.length = r * n₀ := by
          rw [← ClosedStepList.stepCount_def]; exact c₀.iterate_stepCount r hr
        nlinarith [hr]
      rw [Nat.add_sub_cancel' hle_i, List.rotate_length,
        show j + (c₁.steps.length - i) = c₁.steps.length + d by omega,
        ← List.rotate_rotate, List.rotate_length] at h
      exact h.symm
    have htake : (c₁.steps.rotate d).take n₀ = c₀.steps.rotate d := by
      have hfl_eq : c₁.steps = (List.replicate r c₀.steps).flatten := c₀.iterate_steps r hr
      obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
      rw [hfl_eq, rotate_flatten_replicate, hr', List.replicate_succ, List.flatten_cons,
        List.take_left' (by rw [List.length_rotate, ← ClosedStepList.stepCount_def])]
    have htake0 : c₁.steps.take n₀ = c₀.steps := by
      obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
      change ((List.replicate r c₀.steps).flatten).take n₀ = c₀.steps
      rw [hr', List.replicate_succ, List.flatten_cons,
        List.take_left' (ClosedStepList.stepCount_def c₀).symm]
    rw [hrot_c1, htake0] at htake
    exact prim_rotate_ne_self c₀ hprim_c₀ hd_pos hd_lt htake.symm
  let FType := { c : G.ClosedStepList // c.stepCount = n ∧ PeriodicOrbit.mk c = p }
  let eFin : Fin n₀ ≃ FType :=
    Equiv.ofBijective
      (fun j : Fin n₀ ↦
        ⟨c₁.rotate j.val, by rw [ClosedStepList.rotate_stepCount, hc₁_len],
          by rw [PeriodicOrbit.mk_rotate, hc₁_mk]⟩)
      ⟨fun j₁ j₂ h ↦ Fin.ext (hc₁_rot_inj j₁.val j₂.val j₁.isLt j₂.isLt (congrArg
          (fun x ↦ x.val.steps) h)),
       fun ⟨c, _hc_len, hc_mk⟩ ↦ by
         have hrot : c₁.steps ~r c.steps := PeriodicOrbit.mk_eq_mk_iff.mp (hc₁_mk.trans hc_mk.symm)
         obtain ⟨m, hm⟩ := hrot
         have hrot_mod : c₁.steps.rotate (m % c₁.steps.length) = c.steps := by
           rw [← rotate_mod_stepCount_eq, hm]
         have hmod_n0 : ∀ k : ℕ, c₁.steps.rotate k = c₁.steps.rotate (k % n₀) := fun k ↦ by
           conv_lhs => rw [← Nat.div_add_mod k n₀]
           have hm0 : ∀ q : ℕ, c₁.steps.rotate (n₀ * q + k % n₀) = c₁.steps.rotate (k % n₀) := by
             intro q; induction q with
             | zero => simp
             | succ q ih =>
               rw [Nat.mul_succ, show n₀ * q + n₀ + k % n₀ = (n₀ * q + k % n₀) + n₀ by omega,
                 hrot_per, ih]
           exact hm0 (k / n₀)
         refine ⟨⟨(m % c₁.steps.length) % n₀, Nat.mod_lt _ hn₀_pos⟩, Subtype.ext ?_⟩
         ext1
         rw [ClosedStepList.rotate_steps, ← hmod_n0, hrot_mod]⟩
  rw [← Equiv.sum_comp eFin]
  have hhead (j : Fin n₀) :
      ((c₁.rotate j.val).steps.head (c₁.rotate j.val).nonempty) =
        c₀.steps[j.val]'(by simpa [n₀, ClosedStepList.stepCount_def] using j.isLt) := by
    have hfl : c₁.steps = (List.replicate r c₀.steps).flatten := c₀.iterate_steps r hr
    obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    have h1 : (c₁.rotate j.val).steps = c₁.steps.rotate j.val := rfl
    have hlen : c₁.steps.length = r * n₀ := by
      rw [← ClosedStepList.stepCount_def]; exact c₀.iterate_stepCount r hr
    have hget : c₁.steps[j.val]'(by nlinarith [j.isLt]) =
        c₀.steps[j.val]'(by simpa [n₀, ClosedStepList.stepCount_def] using j.isLt) := by
      simp only [hfl, hr', List.replicate_succ, List.flatten_cons]
      exact List.getElem_append_left (by simpa [n₀, ClosedStepList.stepCount_def] using j.isLt)
    rw [List.head_eq_getElem]
    simp only [h1, List.getElem_rotate, Nat.zero_add]
    have hmod_lt : j.val % c₁.steps.length = j.val := Nat.mod_eq_of_lt (by nlinarith [j.isLt])
    simp_rw [hmod_lt]
    exact hget
  have hsum_list : (∑ j : Fin n₀, G.edgeLen (c₀.steps[j.val]).1) = c₀.length := by
    rw [ClosedStepList.length_def]
    exact sum_fin_map_eq_list_sum c₀.steps (fun s ↦ G.edgeLen s.1)
  calc ∑ j : Fin n₀, G.edgeLen ((c₁.rotate j.val).steps.head (c₁.rotate j.val).nonempty).1
      = ∑ j : Fin n₀, G.edgeLen (c₀.steps[j.val]).1 := by
        refine Finset.sum_congr rfl fun j _ ↦ by rw [hhead j]
    _ = c₀.length := hsum_list
    _ = G.primLength p := by
        rw [primLength_def, show G.takePrim p = p₀ from rfl, ← hc₀_mk, orbitLength_mk]

private def funToClosedStepList {G : MetricGraph V BEdge Empty} {m : ℕ}
    (f : Fin (m + 1) → BEdge × Bool)
    (hf : ∀ j : Fin (m + 1), G.stepTgt (f j) = G.stepSrc (f (j + 1))) :
    G.ClosedStepList where
  steps := List.ofFn f
  nonempty := by simp
  isClosed := by
    intro p hp
    have hrot : (List.ofFn f).rotate 1 = List.ofFn (fun j : Fin (m + 1) ↦ f (j + 1)) := by
      refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
      rw [List.getElem_rotate, List.getElem_ofFn, List.getElem_ofFn]
      have hi : i < m + 1 := by simpa using hi2
      have hmod : (i + 1) % (m + 1) = (⟨i, hi⟩ + (1 : Fin (m + 1))).val := by
        simp [Fin.val_add]
      simp [hmod]
    rw [hrot] at hp
    have hzip : (List.ofFn f).zip (List.ofFn (fun j : Fin (m + 1) ↦ f (j + 1))) =
        List.ofFn (fun j : Fin (m + 1) ↦ (f j, f (j + 1))) := by
      refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
      have hi : i < m + 1 := by simpa using hi2
      rw [List.getElem_zip, List.getElem_ofFn, List.getElem_ofFn, List.getElem_ofFn]
    rw [hzip, List.mem_ofFn] at hp
    obtain ⟨j, rfl⟩ := hp
    exact hf j

private lemma prod_map_edgeMult [DecidableEq BEdge] [Fintype BEdge]
    (z : BEdge → ℂ) (l : List (BEdge × Bool)) :
    (l.map (fun s ↦ z s.1)).prod =
      ∏ e : BEdge, z e ^ l.countP (fun s ↦ decide (s.1 = e)) := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.map_cons, List.prod_cons, ih]
    have hpow : (∏ e : BEdge, z e ^ ((a :: tl).countP (fun s ↦ decide (s.1 = e)))) =
        (∏ e : BEdge, if e = a.1 then z e else 1) *
          ∏ e : BEdge, z e ^ tl.countP (fun s ↦ decide (s.1 = e)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      rw [List.countP_cons]
      by_cases he : e = a.1
      · subst he; simp [pow_succ']
      · simp [he, eq_comm]
    rw [hpow, Finset.prod_ite_eq']
    simp

private lemma snoc_castSucc_cons {α : Type*} (k : ℕ) (s₀ u : α) (f : Fin k → α)
    (i : Fin (k + 1)) :
    Fin.cons (α := fun _ ↦ α) s₀ (Fin.snoc (α := fun _ ↦ α) f u) i.castSucc =
      Fin.cons (α := fun _ ↦ α) s₀ f i := by
  refine Fin.cases ?_ ?_ i
  · simp
  · intro i'
    rw [Fin.castSucc_succ, Fin.cons_succ, Fin.cons_succ, Fin.snoc_castSucc]

private lemma snoc_cons_last {α : Type*} (k : ℕ) (s₀ u : α) (f : Fin k → α) :
    Fin.cons (α := fun _ ↦ α) s₀ (Fin.snoc (α := fun _ ↦ α) f u) (Fin.last (k + 1)) = u := by
  rw [show Fin.last (k + 1) = (Fin.last k).succ by rfl, Fin.cons_succ, Fin.snoc_last]

private lemma snoc_apply_eq_cons_add_one {α : Type*} (m : ℕ) (s₀ : α) (f : Fin m → α)
    (j : Fin (m + 1)) :
    Fin.snoc (α := fun _ ↦ α) f s₀ j = Fin.cons (α := fun _ ↦ α) s₀ f (j + 1) := by
  by_cases hj : j.val < m
  · have hm1 : 1 < m + 1 := by omega
    have h1 : (1 : Fin (m + 1)).val = 1 := Nat.mod_eq_of_lt hm1
    have hcast : j = Fin.castSucc ⟨j.val, hj⟩ := Fin.ext rfl
    have hj1 : j + 1 = Fin.succ ⟨j.val, hj⟩ := by
      rw [Fin.ext_iff, Fin.val_add, h1, Fin.val_succ]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hj1, Fin.cons_succ]
    conv_lhs => rw [hcast]
    rw [Fin.snoc_castSucc]
  · have hjm : j = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
    have hj1 : j + 1 = (0 : Fin (m + 1)) := by
      ext
      rw [hjm]
      simp
    rw [hj1, Fin.cons_zero, hjm, Fin.snoc_last]

private lemma matrix_pow_succ_apply {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℂ) : ∀ (k : ℕ) (s₀ s : α),
    (M ^ (k + 1)) s₀ s =
      ∑ f : Fin k → α, ∏ j : Fin (k + 1),
        M (Fin.cons (α := fun _ ↦ α) s₀ f j) (Fin.snoc (α := fun _ ↦ α) f s j) := by
  intro k
  induction k with
  | zero =>
    intro s₀ s
    rw [pow_one, Fintype.sum_unique, Fin.prod_univ_one, Fin.cons_zero,
      show (0 : Fin 1) = Fin.last 0 by rfl, Fin.snoc_last]
  | succ k ih =>
    intro s₀ s
    rw [pow_succ, Matrix.mul_apply]
    have hsplit : (∑ u : α, (M ^ (k + 1)) s₀ u * M u s) =
        ∑ p : (Fin k → α) × α,
          (∏ i : Fin (k + 1),
            M (Fin.cons (α := fun _ ↦ α) s₀ p.1 i)
              (Fin.snoc (α := fun _ ↦ α) p.1 p.2 i)) * M p.2 s := by
      simp_rw [ih, Finset.sum_mul]
      rw [Finset.sum_comm, Fintype.sum_prod_type]
    rw [hsplit]
    let eSnoc : (Fin k → α) × α ≃ (Fin (k + 1) → α) :=
      { toFun := fun p ↦ Fin.snoc (α := fun _ ↦ α) p.1 p.2
        invFun := fun g ↦ (Fin.init g, g (Fin.last k))
        left_inv := fun p ↦ Prod.ext (by ext i; simp [Fin.init]) (by simp)
        right_inv := fun g ↦ by
          ext i
          refine Fin.lastCases ?_ ?_ i
          · simp
          · intro j; simp [Fin.init] }
    rw [← Equiv.sum_comp eSnoc.symm]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    have hg_snoc : Fin.snoc (α := fun _ ↦ α) (Fin.init g) (g (Fin.last k)) = g :=
      eSnoc.right_inv g
    have hcons_eq (i : Fin (k + 1)) :
        Fin.cons (α := fun _ ↦ α) s₀ g i.castSucc =
          Fin.cons (α := fun _ ↦ α) s₀ (Fin.init g) i := by
      conv_lhs => rw [← hg_snoc]
      exact snoc_castSucc_cons k s₀ (g (Fin.last k)) (Fin.init g) i
    change (∏ i : Fin (k + 1),
        M (Fin.cons (α := fun _ ↦ α) s₀ (Fin.init g) i)
          (Fin.snoc (α := fun _ ↦ α) (Fin.init g) (g (Fin.last k)) i)) *
        M (g (Fin.last k)) s =
      ∏ j : Fin (k + 2),
        M (Fin.cons (α := fun _ ↦ α) s₀ g j) (Fin.snoc (α := fun _ ↦ α) g s j)
    rw [hg_snoc]
    conv_rhs => rw [Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [hcons_eq, Fin.snoc_castSucc]
    · rw [Fin.snoc_last]
      change M (g (Fin.last k)) s = M (Fin.cons (α := fun _ ↦ α) s₀ g (Fin.last k).succ) s
      rw [Fin.cons_succ]

/-- Exact trace expansion of `lengthDiag * (diagProp z * scatteringMatrix) ^ (m + 1)`:
equals the sum over all periodic orbits of step count `m + 1` of
`primLength p * scatteringWeight p * ∏ e, z e ^ p.edgeMult e`. -/
theorem trace_lengthDiag_mul_diagProp_scatteringMatrix_pow [Fintype BEdge] [DecidableEq BEdge]
    (G : MetricGraph V BEdge Empty) (z : BEdge → ℂ) (m : ℕ) :
    (G.lengthDiag * (G.diagProp z * G.scatteringMatrix) ^ (m + 1)).trace =
      ∑' p : { p : G.PeriodicOrbit // G.orbitStepCount p = m + 1 },
        ((G.primLength p.val * G.scatteringWeight p.val : ℝ) : ℂ) *
          ∏ e : BEdge, z e ^ p.val.edgeMult e := by
  let _ : Fintype { c : G.ClosedStepList // c.stepCount = m + 1 } :=
    @Fintype.ofFinite _ (G.finite_closedStepList_stepCount (m + 1))
  let _ : Fintype { p : G.PeriodicOrbit // G.orbitStepCount p = m + 1 } :=
    @Fintype.ofFinite _ (G.finite_periodicOrbit_stepCount (m + 1))
  rw [tsum_fintype]
  let M : Matrix (BEdge × Bool) (BEdge × Bool) ℂ := G.diagProp z * G.scatteringMatrix
  have hM_apply (s₁ s₂ : BEdge × Bool) : M s₁ s₂ = z s₁.1 * G.scatteringMatrix s₁ s₂ := by
    simp [M, Matrix.mul_apply, diagProp_apply]
  have htrace : (G.lengthDiag * M ^ (m + 1)).trace =
      ∑ g : Fin (m + 1) → BEdge × Bool,
        (G.edgeLen (g 0).1 : ℂ) * ∏ j : Fin (m + 1), M (g j) (g (j + 1)) := by
    rw [Matrix.trace]
    have hdiag (s₀ : BEdge × Bool) :
        (G.lengthDiag * M ^ (m + 1)) s₀ s₀ = (G.edgeLen s₀.1 : ℂ) * (M ^ (m + 1)) s₀ s₀ := by
      simp [Matrix.mul_apply, lengthDiag_apply]
    simp_rw [Matrix.diag_apply, hdiag, matrix_pow_succ_apply, Finset.mul_sum]
    let eCons : (BEdge × Bool) × (Fin m → BEdge × Bool) ≃ (Fin (m + 1) → BEdge × Bool) :=
      { toFun := fun p ↦ Fin.cons (α := fun _ ↦ BEdge × Bool) p.1 p.2
        invFun := fun g ↦ (g 0, Fin.tail g)
        left_inv := fun p ↦ Prod.ext (by simp) (funext fun _ ↦ by simp [Fin.tail])
        right_inv := fun g ↦ funext fun i ↦
          Fin.cases (by simp) (fun _ ↦ by simp [Fin.tail]) i }
    rw [← Equiv.sum_comp eCons
      (fun g : Fin (m + 1) → BEdge × Bool ↦
        (G.edgeLen (g 0).1 : ℂ) * ∏ j : Fin (m + 1), M (g j) (g (j + 1)))]
    rw [Fintype.sum_prod_type (α₁ := BEdge × Bool) (α₂ := Fin m → BEdge × Bool)]
    refine Finset.sum_congr rfl fun s₀ _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    change (G.edgeLen s₀.1 : ℂ) *
        ∏ j : Fin (m + 1),
          M (Fin.cons (α := fun _ ↦ BEdge × Bool) s₀ p j)
            (Fin.snoc (α := fun _ ↦ BEdge × Bool) p s₀ j) =
      (G.edgeLen (Fin.cons (α := fun _ ↦ BEdge × Bool) s₀ p 0).1 : ℂ) *
        ∏ j : Fin (m + 1),
          M (Fin.cons (α := fun _ ↦ BEdge × Bool) s₀ p j)
            (Fin.cons (α := fun _ ↦ BEdge × Bool) s₀ p (j + 1))
    rw [Fin.cons_zero]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [snoc_apply_eq_cons_add_one]
  let CSub := { g : Fin (m + 1) → BEdge × Bool //
    ∀ j : Fin (m + 1), G.stepTgt (g j) = G.stepSrc (g (j + 1)) }
  let _ : Fintype CSub := @Fintype.ofFinite _ Subtype.finite
  have hsub : (∑ g : Fin (m + 1) → BEdge × Bool,
        (G.edgeLen (g 0).1 : ℂ) * ∏ j : Fin (m + 1), M (g j) (g (j + 1))) =
      ∑ g : CSub,
        (G.edgeLen (g.val 0).1 : ℂ) *
          ((∏ j : Fin (m + 1), z (g.val j).1) *
            ((∏ j : Fin (m + 1), G.stepScattering (g.val j) (g.val (j + 1)) : ℝ) : ℂ)) := by
    classical
    have hsplit (g : Fin (m + 1) → BEdge × Bool) :
        (G.edgeLen (g 0).1 : ℂ) * ∏ j : Fin (m + 1), M (g j) (g (j + 1)) =
          if ∀ j : Fin (m + 1), G.stepTgt (g j) = G.stepSrc (g (j + 1)) then
            (G.edgeLen (g 0).1 : ℂ) *
              ((∏ j : Fin (m + 1), z (g j).1) *
                ((∏ j : Fin (m + 1), G.stepScattering (g j) (g (j + 1)) : ℝ) : ℂ))
          else 0 := by
      split_ifs with hg
      · congr 1
        push_cast
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [hM_apply, G.scatteringMatrix_eq_of_stepTgt_eq (hg j)]
      · push Not at hg
        obtain ⟨j₀, hj₀⟩ := hg
        have hzero : (∏ j : Fin (m + 1), M (g j) (g (j + 1))) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j₀)
            (by rw [hM_apply, G.scatteringMatrix_eq_zero_of_stepTgt_ne hj₀, mul_zero])
        rw [hzero, mul_zero]
    simp_rw [hsplit]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.sum_coe_sort]
    let eFilt : { g : Fin (m + 1) → BEdge × Bool //
          g ∈ Finset.univ.filter
            (fun g : Fin (m + 1) → BEdge × Bool ↦
              ∀ j : Fin (m + 1), G.stepTgt (g j) = G.stepSrc (g (j + 1))) } ≃ CSub :=
      Equiv.subtypeEquivRight fun _ ↦ by simp
    exact Equiv.sum_comp eFilt (fun g : CSub ↦
      (G.edgeLen (g.val 0).1 : ℂ) *
        ((∏ j : Fin (m + 1), z (g.val j).1) *
          ((∏ j : Fin (m + 1), G.stepScattering (g.val j) (g.val (j + 1)) : ℝ) : ℂ)))
  let eC : CSub ≃ { c : G.ClosedStepList // c.stepCount = m + 1 } :=
    { toFun := fun g ↦ ⟨funToClosedStepList g.val g.property, by
        simp [funToClosedStepList, ClosedStepList.stepCount_def]⟩
      invFun := fun c ↦
        have hc : c.val.steps.length = m + 1 := by
          rw [← ClosedStepList.stepCount_def, c.property]
        ⟨fun j ↦ c.val.steps[j.val]'(hc.symm ▸ j.isLt),
        fun j ↦ by
          have hzip_mem :
              (c.val.steps[j.val]'(hc.symm ▸ j.isLt),
                c.val.steps[(j + 1).val]'(hc.symm ▸ (j + 1).isLt))
              ∈ c.val.steps.zip (c.val.steps.rotate 1) := by
            have hlen_zip : (c.val.steps.zip (c.val.steps.rotate 1)).length = m + 1 := by
              simp [hc]
            have hmem := List.getElem_mem (l := c.val.steps.zip (c.val.steps.rotate 1))
              (n := j.val) (by omega)
            have hj_eq : (c.val.steps.zip (c.val.steps.rotate 1))[j.val]'(by omega) =
                (c.val.steps[j.val]'(hc.symm ▸ j.isLt),
                  c.val.steps[(j + 1).val]'(hc.symm ▸ (j + 1).isLt)) := by
              rw [List.getElem_zip, List.getElem_rotate]
              congr 1
              have hm0 : (j.val + 1) % c.val.steps.length = (j + 1).val := by
                rw [hc]
                by_cases hm_zero : m = 0
                · subst hm_zero
                  have hj0 : j.val = 0 := by omega
                  have hj1 : (j + 1).val = 0 := by omega
                  rw [hj0, hj1]
                · have hm1 : 1 < m + 1 := by omega
                  simp [Fin.val_add, Nat.mod_eq_of_lt hm1]
              have hst (a b : ℕ) (ha : a < c.val.steps.length) (hb : b < c.val.steps.length)
                  (hab : a = b) : c.val.steps[a]'ha = c.val.steps[b]'hb := by
                subst hab; rfl
              exact hst _ _ _ _ hm0
            rwa [hj_eq] at hmem
          exact c.val.isClosed _ hzip_mem⟩
      left_inv := fun g ↦ by
        ext1; funext j
        dsimp [funToClosedStepList]
        exact List.getElem_ofFn (by rw [List.length_ofFn]; exact j.isLt)
      right_inv := fun c ↦ by
        ext1; ext1
        have hc : c.val.steps.length = m + 1 := by
          rw [← ClosedStepList.stepCount_def, c.property]
        refine List.ext_getElem (by simp [funToClosedStepList, hc]) fun i hi1 hi2 ↦ ?_
        have hi_lt : i < m + 1 := by simpa [hc] using hi2
        dsimp [funToClosedStepList]
        exact List.getElem_ofFn (by rw [List.length_ofFn]; exact hi_lt) }
  have hclosed : (∑ g : CSub,
        (G.edgeLen (g.val 0).1 : ℂ) *
          ((∏ j : Fin (m + 1), z (g.val j).1) *
            ((∏ j : Fin (m + 1), G.stepScattering (g.val j) (g.val (j + 1)) : ℝ) : ℂ))) =
      ∑ c : { c : G.ClosedStepList // c.stepCount = m + 1 },
        (G.edgeLen (c.val.steps.head c.val.nonempty).1 : ℂ) *
          (((G.scatteringWeight (PeriodicOrbit.mk c.val) : ℝ) : ℂ) *
            ∏ e : BEdge, z e ^ (PeriodicOrbit.mk c.val).edgeMult e) := by
    rw [← Equiv.sum_comp eC.symm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hc_len : c.val.steps.length = m + 1 := by
      rw [← ClosedStepList.stepCount_def, c.property]
    have hhead : (eC.symm c).val 0 = c.val.steps.head c.val.nonempty := by
      rw [List.head_eq_getElem]; rfl
    have hz_prod : (∏ j : Fin (m + 1), z ((eC.symm c).val j).1) =
        ∏ e : BEdge, z e ^ (PeriodicOrbit.mk c.val).edgeMult e := by
      simp_rw [PeriodicOrbit.edgeMult_mk, ClosedStepList.edgeMult_def]
      rw [← prod_map_edgeMult]
      have hfin : (∏ j : Fin c.val.steps.length, z (c.val.steps[j.val]).1) =
          (c.val.steps.map (fun s ↦ z s.1)).prod :=
        prod_fin_map_eq_list_prod c.val.steps (fun s ↦ z s.1)
      rw [← hfin]
      refine (Fin.prod_congr' (fun i ↦ z (c.val.steps[i]'(by omega)).1) hc_len.symm).trans ?_
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rfl
    have hsc_prod : (∏ j : Fin (m + 1), G.stepScattering ((eC.symm c).val j)
        ((eC.symm c).val (j + 1))) = G.scatteringWeight (PeriodicOrbit.mk c.val) := by
      rw [scatteringWeight_mk]
      have hzip_len : (c.val.steps.zip (c.val.steps.rotate 1)).length = m + 1 := by
        simp [hc_len]
      have hfin := prod_fin_map_eq_list_prod (c.val.steps.zip (c.val.steps.rotate 1))
        (fun q ↦ G.stepScattering q.1 q.2)
      have hrhs : (∏ j : Fin (c.val.steps.zip (c.val.steps.rotate 1)).length,
            G.stepScattering (c.val.steps.zip (c.val.steps.rotate 1))[j.val].1
              (c.val.steps.zip (c.val.steps.rotate 1))[j.val].2) =
          ∏ j : Fin (m + 1),
            G.stepScattering (c.val.steps.zip (c.val.steps.rotate 1))[j.val].1
              (c.val.steps.zip (c.val.steps.rotate 1))[j.val].2 := by
        simpa [Fin.val_cast] using
          ((Fin.castOrderIso hzip_len.symm).toEquiv.prod_comp
            (fun j : Fin (c.val.steps.zip (c.val.steps.rotate 1)).length ↦
              G.stepScattering (c.val.steps.zip (c.val.steps.rotate 1))[j.val].1
                (c.val.steps.zip (c.val.steps.rotate 1))[j.val].2)).symm
      rw [← hfin, hrhs]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [List.getElem_zip, List.getElem_rotate]
      congr 2
      have hm0 : (j + 1).val = (j.val + 1) % c.val.steps.length := by
        rw [hc_len]
        by_cases hm_zero : m = 0
        · subst hm_zero
          have hj0 : j.val = 0 := by omega
          have hj1 : (j + 1).val = 0 := by omega
          rw [hj0, hj1]
        · have hm1 : 1 < m + 1 := by omega
          simp [Fin.val_add, Nat.mod_eq_of_lt hm1]
      have hst (a b : ℕ) (ha : a < c.val.steps.length) (hb : b < c.val.steps.length)
          (hab : a = b) : c.val.steps[a]'ha = c.val.steps[b]'hb := by
        subst hab; rfl
      exact hst _ _ _ _ hm0
    rw [hhead, hz_prod, hsc_prod]
    ring
  rw [htrace, hsub, hclosed]
  classical
  let fOrb : { c : G.ClosedStepList // c.stepCount = m + 1 } →
      { p : G.PeriodicOrbit // G.orbitStepCount p = m + 1 } := fun c ↦
    ⟨PeriodicOrbit.mk c.val, by rw [orbitStepCount_mk, c.property]⟩
  have hfw :
      (∑ p : { p : G.PeriodicOrbit // G.orbitStepCount p = m + 1 },
        ∑ c ∈ Finset.univ.filter (fun c ↦ fOrb c = p),
          (G.edgeLen (c.val.steps.head c.val.nonempty).1 : ℂ) *
            (((G.scatteringWeight (PeriodicOrbit.mk c.val) : ℝ) : ℂ) *
              ∏ e : BEdge, z e ^ (PeriodicOrbit.mk c.val).edgeMult e)) =
      ∑ c : { c : G.ClosedStepList // c.stepCount = m + 1 },
        (G.edgeLen (c.val.steps.head c.val.nonempty).1 : ℂ) *
          (((G.scatteringWeight (PeriodicOrbit.mk c.val) : ℝ) : ℂ) *
            ∏ e : BEdge, z e ^ (PeriodicOrbit.mk c.val).edgeMult e) := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_eq_single (fOrb c) (fun p _ hp ↦ by simp [Ne.symm hp])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  rw [← hfw]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hfib : ∑ c ∈ Finset.univ.filter (fun c ↦ fOrb c = p),
        (G.edgeLen (c.val.steps.head c.val.nonempty).1 : ℂ) *
          (((G.scatteringWeight (PeriodicOrbit.mk c.val) : ℝ) : ℂ) *
            ∏ e : BEdge, z e ^ (PeriodicOrbit.mk c.val).edgeMult e) =
      (∑ c ∈ Finset.univ.filter (fun c ↦ fOrb c = p),
        (G.edgeLen (c.val.steps.head c.val.nonempty).1 : ℂ)) *
        (((G.scatteringWeight p.val : ℝ) : ℂ) * ∏ e : BEdge, z e ^ p.val.edgeMult e) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hmk : PeriodicOrbit.mk c.val = p.val := congrArg Subtype.val (Finset.mem_filter.mp hc).2
    rw [hmk]
  rw [hfib]
  have hhead_fib : (∑ c ∈ Finset.univ.filter (fun c ↦ fOrb c = p),
      (G.edgeLen (c.val.steps.head c.val.nonempty).1 : ℂ)) = (G.primLength p.val : ℂ) := by
    let FType := { c : G.ClosedStepList // c.stepCount = m + 1 ∧ PeriodicOrbit.mk c = p.val }
    let _ : Fintype FType :=
      @Fintype.ofFinite _ (Finite.of_injective
        (fun c : FType ↦ (⟨c.val, c.property.1⟩ : { c : G.ClosedStepList // c.stepCount = m + 1 }))
        fun a b h ↦ Subtype.ext (congrArg (Subtype.val :
          { c : G.ClosedStepList // c.stepCount = m + 1 } → _) h))
    let eF : { c : { c : G.ClosedStepList // c.stepCount = m + 1 } // fOrb c = p } ≃ FType :=
      { toFun := fun c ↦ ⟨c.val.val, c.val.property, congrArg Subtype.val c.property⟩
        invFun := fun c ↦ ⟨⟨c.val, c.property.1⟩, Subtype.ext c.property.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hsum_cast : (∑ c ∈ Finset.univ.filter (fun c ↦ fOrb c = p),
          (G.edgeLen (c.val.steps.head c.val.nonempty).1 : ℂ)) =
        ((∑ c : FType, G.edgeLen (c.val.steps.head c.val.nonempty).1 : ℝ) : ℂ) := by
      push_cast
      rw [← Finset.sum_coe_sort (Finset.univ.filter (fun c ↦ fOrb c = p))]
      have hmem : ∀ c : { c : G.ClosedStepList // c.stepCount = m + 1 },
          c ∈ Finset.univ.filter (fun c ↦ fOrb c = p) ↔ fOrb c = p := by
        intro c; simp
      let eFilter : { c : { c : G.ClosedStepList // c.stepCount = m + 1 } //
          c ∈ Finset.univ.filter (fun c ↦ fOrb c = p) } ≃ FType :=
        (Equiv.subtypeEquivRight hmem).trans eF
      exact Equiv.sum_comp eFilter
        (fun c : FType ↦ (G.edgeLen (c.val.steps.head c.val.nonempty).1 : ℂ))
    rw [hsum_cast, sum_fiber_head_edgeLen p.val p.property]
  rw [hhead_fib]
  push_cast
  ring

end EdgeMultiplicityAndTrace

section DiscreteFourierBound

variable {V BEdge : Type*} [Fintype BEdge] [DecidableEq BEdge]

/-- Uniform discrete Fourier bound on the grouped periodic-orbit weights: for every
connected compact rayless metric multigraph `G` and every edge-multiplicity vector
`α : BEdge → ℕ`, `|G.orbitMultWeight α| ≤ 2 * G.totalLen`. -/
theorem abs_orbitMultWeight_le_two_mul_totalLen [Nonempty BEdge]
    {G : MetricGraph V BEdge Empty} (hG : G.IsConnected) (α : BEdge → ℕ) :
    |G.orbitMultWeight α| ≤ 2 * G.totalLen := by
  classical
  by_cases hα : α = 0
  · subst hα
    rw [G.orbitMultWeight_zero, abs_zero]
    linarith [G.totalLen_nonneg]
  · have hsum_pos : 0 < ∑ e : BEdge, α e := by
      obtain ⟨e₀, he₀⟩ : ∃ e₀ : BEdge, α e₀ ≠ 0 := by
        by_contra h; push Not at h; exact hα (funext h)
      exact lt_of_lt_of_le (Nat.pos_of_ne_zero he₀)
        (Finset.single_le_sum (fun e _ ↦ Nat.zero_le (α e)) (Finset.mem_univ e₀))
    set m := (∑ e : BEdge, α e) - 1
    have hm : ∑ e : BEdge, α e = m + 1 := (Nat.sub_add_cancel hsum_pos).symm
    let Θ := (e : BEdge) → Fin (α e + 1)
    let zθ : Θ → BEdge → ℂ := fun θ e ↦
      Complex.exp (((2 : ℝ) : ℂ) * Real.pi * Complex.I * (θ e : ℂ) / ((α e : ℂ) + 1))
    have hz_unit (θ : Θ) (e : BEdge) : zθ θ e ∈ unitary ℂ := by
      rw [Unitary.mem_iff, Complex.star_def, ← Complex.exp_conj]
      have hconj : (starRingEnd ℂ)
          (((2 : ℝ) : ℂ) * Real.pi * Complex.I * (θ e : ℂ) / ((α e : ℂ) + 1)) =
          -(((2 : ℝ) : ℂ) * Real.pi * Complex.I * (θ e : ℂ) / ((α e : ℂ) + 1)) := by
        simp only [ofReal_ofNat, map_ofNat, map_div₀, map_mul, conj_ofReal, conj_I, mul_neg,
          map_natCast, neg_mul, map_add, map_one, neg_div]
      constructor <;> rw [hconj, ← Complex.exp_add] <;> simp
    have hM_norm (θ : Θ) :
        ‖(G.lengthDiag * (G.diagProp (zθ θ) * G.scatteringMatrix) ^ (m + 1)).trace‖ ≤
          2 * G.totalLen := by
      let U := G.diagProp (zθ θ) * G.scatteringMatrix
      have hU_mem : U ∈ Matrix.unitaryGroup (BEdge × Bool) ℂ :=
        Submonoid.mul_mem _ (G.diagProp_mem_unitaryGroup (hz_unit θ))
          (scatteringMatrix_mem_unitaryGroup hG)
      have hUpow_mem : U ^ (m + 1) ∈ Matrix.unitaryGroup (BEdge × Bool) ℂ :=
        Submonoid.pow_mem _ hU_mem (m + 1)
      have hUpow_norm : ‖U ^ (m + 1)‖ ≤ 1 := by
        have hmul : ‖U ^ (m + 1)‖ * ‖U ^ (m + 1)‖ ≤ 1 := by
          rw [← Matrix.l2_opNorm_conjTranspose_mul_self, ← Matrix.star_eq_conjTranspose,
            Matrix.mem_unitaryGroup_iff'.mp hUpow_mem, ← Matrix.diagonal_one,
            Matrix.l2_opNorm_diagonal]
          exact (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun _ ↦ by simp)
        nlinarith [norm_nonneg (U ^ (m + 1))]
      have hdiag (s : BEdge × Bool) :
          ‖(G.lengthDiag * U ^ (m + 1)) s s‖ ≤ G.edgeLen s.1 := by
        have hm_apply : (G.lengthDiag * U ^ (m + 1)) s s =
            (G.edgeLen s.1 : ℂ) * (U ^ (m + 1)) s s := by
          simp [Matrix.mul_apply, lengthDiag_apply]
        rw [hm_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (G.edgeLen_pos s.1).le]
        exact mul_le_of_le_one_right (G.edgeLen_pos s.1).le
          ((Matrix.norm_apply_le_l2_opNorm (U ^ (m + 1)) s s).trans hUpow_norm)
      calc ‖(G.lengthDiag * U ^ (m + 1)).trace‖
          = ‖∑ s : BEdge × Bool, (G.lengthDiag * U ^ (m + 1)) s s‖ := by
            simp [Matrix.trace]
        _ ≤ ∑ s : BEdge × Bool, ‖(G.lengthDiag * U ^ (m + 1)) s s‖ := norm_sum_le _ _
        _ ≤ ∑ s : BEdge × Bool, G.edgeLen s.1 := Finset.sum_le_sum fun s _ ↦ hdiag s
        _ = 2 * G.totalLen := by
            rw [Fintype.sum_prod_type]
            simp only [Fintype.sum_bool]
            rw [Finset.sum_add_distrib, ← two_mul, totalLen_def]
    have hcard_pos : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast Fintype.card_pos
    have hcard_ne : (Fintype.card Θ : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
    let _ : Fintype { p : G.PeriodicOrbit // G.orbitStepCount p = m + 1 } :=
      @Fintype.ofFinite _ (G.finite_periodicOrbit_stepCount (m + 1))
    have hdft :
        ((Fintype.card Θ : ℂ)⁻¹) * ∑ θ : Θ,
          (∏ e : BEdge, star (zθ θ e) ^ α e) *
            (G.lengthDiag * (G.diagProp (zθ θ) * G.scatteringMatrix) ^ (m + 1)).trace =
          (G.orbitMultWeight α : ℂ) := by
      have hexp (θ : Θ) :
          (G.lengthDiag * (G.diagProp (zθ θ) * G.scatteringMatrix) ^ (m + 1)).trace =
            ∑ p : { p : G.PeriodicOrbit // G.orbitStepCount p = m + 1 },
              ((G.primLength p.val * G.scatteringWeight p.val : ℝ) : ℂ) *
                ∏ e : BEdge, zθ θ e ^ p.val.edgeMult e := by
        rw [G.trace_lengthDiag_mul_diagProp_scatteringMatrix_pow (zθ θ) m, tsum_fintype]
      have hcomm :
          (∑ θ : Θ, (∏ e : BEdge, star (zθ θ e) ^ α e) *
            (G.lengthDiag * (G.diagProp (zθ θ) * G.scatteringMatrix) ^ (m + 1)).trace) =
          ∑ p : { p : G.PeriodicOrbit // G.orbitStepCount p = m + 1 },
            ∑ θ : Θ, (∏ e : BEdge, star (zθ θ e) ^ α e) *
              (((G.primLength p.val * G.scatteringWeight p.val : ℝ) : ℂ) *
                ∏ e : BEdge, zθ θ e ^ p.val.edgeMult e) := by
        simp_rw [hexp, Finset.mul_sum]
        exact Finset.sum_comm
      rw [hcomm]
      have hsum_orth (p : { p : G.PeriodicOrbit // G.orbitStepCount p = m + 1 }) :
          (∑ θ : Θ, (∏ e : BEdge, star (zθ θ e) ^ α e) *
            (((G.primLength p.val * G.scatteringWeight p.val : ℝ) : ℂ) *
              ∏ e : BEdge, zθ θ e ^ p.val.edgeMult e)) =
          if p.val.edgeMult = α then
            (Fintype.card Θ : ℂ) * ((G.primLength p.val * G.scatteringWeight p.val : ℝ) : ℂ)
          else 0 := by
        have hpull : (∑ θ : Θ, (∏ e : BEdge, star (zθ θ e) ^ α e) *
              (((G.primLength p.val * G.scatteringWeight p.val : ℝ) : ℂ) *
                ∏ e : BEdge, zθ θ e ^ p.val.edgeMult e)) =
            ((G.primLength p.val * G.scatteringWeight p.val : ℝ) : ℂ) *
              ∑ θ : Θ, ∏ e : BEdge, (star (zθ θ e) ^ α e * zθ θ e ^ p.val.edgeMult e) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun θ _ ↦ ?_
          rw [mul_left_comm (∏ e : BEdge, star (zθ θ e) ^ α e), ← Finset.prod_mul_distrib]
        rw [hpull]
        have hfactor : (∑ θ : Θ, ∏ e : BEdge,
              (star (zθ θ e) ^ α e * zθ θ e ^ p.val.edgeMult e)) =
            ∏ e : BEdge, ∑ j : Fin (α e + 1),
              Complex.exp (((2 : ℝ) : ℂ) * Real.pi * Complex.I *
                (((p.val.edgeMult e : ℤ) - (α e : ℤ)) : ℂ) *
                  (j : ℂ) / ((α e : ℂ) + 1)) := by
          have hterm (θ : Θ) (e : BEdge) :
              star (zθ θ e) ^ α e * zθ θ e ^ p.val.edgeMult e =
                Complex.exp (((2 : ℝ) : ℂ) * Real.pi * Complex.I *
                  (((p.val.edgeMult e : ℤ) - (α e : ℤ)) : ℂ) *
                    (θ e : ℂ) / ((α e : ℂ) + 1)) := by
            have hstar : star (zθ θ e) = Complex.exp
                (-(((2 : ℝ) : ℂ) * Real.pi * Complex.I * (θ e : ℂ) / ((α e : ℂ) + 1))) := by
              rw [Complex.star_def, ← Complex.exp_conj]
              congr 1
              simp only [ofReal_ofNat, map_ofNat, map_div₀, map_mul, conj_ofReal, conj_I, mul_neg,
                map_natCast, neg_mul, map_add, map_one, neg_div]
            rw [hstar, ← exp_natCast_mul, ← exp_natCast_mul, ← Complex.exp_add]
            congr 1
            push_cast
            ring
          simp_rw [hterm]
          exact (Fintype.prod_sum fun (e : BEdge) (j : Fin (α e + 1)) ↦
            Complex.exp (((2 : ℝ) : ℂ) * Real.pi * Complex.I *
              (((p.val.edgeMult e : ℤ) - (α e : ℤ)) : ℂ) * (j : ℂ) / ((α e : ℂ) + 1))).symm
        rw [hfactor]
        split_ifs with hp_eq
        · have hcardΘ : (Fintype.card Θ : ℂ) = ∏ e : BEdge, ((α e + 1 : ℕ) : ℂ) := by
            simp [Θ, Fintype.card_pi]
          rw [hcardΘ]
          simp [hp_eq]
          ring
        · have hsum_eq : ∑ e : BEdge, p.val.edgeMult e = ∑ e : BEdge, α e := by
            rw [p.val.sum_edgeMult, p.property, hm]
          have hex : ∃ e₀ : BEdge, p.val.edgeMult e₀ < α e₀ := by
            by_contra hge
            push Not at hge
            have heq : ∀ e ∈ (Finset.univ : Finset BEdge), α e = p.val.edgeMult e :=
              (Finset.sum_eq_sum_iff_of_le (fun e _ ↦ hge e)).mp hsum_eq.symm
            exact hp_eq (funext fun e ↦ (heq e (Finset.mem_univ e)).symm)
          obtain ⟨e₀, he₀⟩ := hex
          have hzero : (∑ j : Fin (α e₀ + 1),
              Complex.exp (((2 : ℝ) : ℂ) * Real.pi * Complex.I *
                (((p.val.edgeMult e₀ : ℤ) - (α e₀ : ℤ)) : ℂ) *
                  (j : ℂ) / ((α e₀ : ℂ) + 1))) = 0 := by
            let ω := Complex.exp (((2 : ℝ) : ℂ) * Real.pi * Complex.I *
              (((p.val.edgeMult e₀ : ℤ) - (α e₀ : ℤ)) : ℂ) / ((α e₀ : ℂ) + 1))
            have hsum_pow : (∑ j : Fin (α e₀ + 1),
                Complex.exp (((2 : ℝ) : ℂ) * Real.pi * Complex.I *
                  (((p.val.edgeMult e₀ : ℤ) - (α e₀ : ℤ)) : ℂ) *
                    (j : ℂ) / ((α e₀ : ℂ) + 1))) =
                ∑ j ∈ Finset.range (α e₀ + 1), ω ^ j := by
              rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
                Complex.exp (((2 : ℝ) : ℂ) * Real.pi * Complex.I *
                  (((p.val.edgeMult e₀ : ℤ) - (α e₀ : ℤ)) : ℂ) *
                    (j : ℂ) / ((α e₀ : ℂ) + 1)))]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← exp_natCast_mul]
              congr 1; ring
            have hω_pow : ω ^ (α e₀ + 1) = 1 := by
              rw [← exp_natCast_mul]
              have harg : ((α e₀ + 1 : ℕ) : ℂ) * (((2 : ℝ) : ℂ) * Real.pi * Complex.I *
                  (((p.val.edgeMult e₀ : ℤ) - (α e₀ : ℤ)) : ℂ) / ((α e₀ : ℂ) + 1)) =
                  (((p.val.edgeMult e₀ : ℤ) - (α e₀ : ℤ)) : ℂ) *
                    (((2 : ℝ) : ℂ) * Real.pi * Complex.I) := by
                have hden : ((α e₀ : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (α e₀)
                push_cast; field_simp [hden]
              rw [harg]
              simpa [mul_assoc] using Complex.exp_int_mul_two_pi_mul_I
                ((p.val.edgeMult e₀ : ℤ) - (α e₀ : ℤ))
            have hω_ne : ω ≠ 1 := by
              intro h1
              rw [Complex.exp_eq_one_iff] at h1
              obtain ⟨k, hk⟩ := h1
              have hdiv : (((p.val.edgeMult e₀ : ℤ) - (α e₀ : ℤ) : ℝ) / ((α e₀ : ℝ) + 1)) =
                  (k : ℝ) := by
                have hden : ((α e₀ : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (α e₀)
                have h2piI : (((2 : ℝ) : ℂ) * Real.pi * Complex.I : ℂ) ≠ 0 := by
                  simp [Real.pi_ne_zero, Complex.I_ne_zero]
                have hceq : ((((p.val.edgeMult e₀ : ℤ) - (α e₀ : ℤ) : ℝ) /
                    ((α e₀ : ℝ) + 1) : ℝ) : ℂ) = ((k : ℝ) : ℂ) := by
                  have hk' := congrArg (fun z : ℂ ↦ z / (((2 : ℝ) : ℂ) * Real.pi * Complex.I)) hk
                  push_cast
                  calc ((((p.val.edgeMult e₀ : ℤ) - (α e₀ : ℤ)) : ℂ) / ((α e₀ : ℂ) + 1))
                      = (((2 : ℝ) : ℂ) * Real.pi * Complex.I *
                          (((p.val.edgeMult e₀ : ℤ) - (α e₀ : ℤ)) : ℂ) / ((α e₀ : ℂ) + 1)) /
                            (((2 : ℝ) : ℂ) * Real.pi * Complex.I) := by
                        field_simp [h2piI, hden]
                    _ = ((k : ℂ) * (((2 : ℝ) : ℂ) * Real.pi * Complex.I)) /
                          (((2 : ℝ) : ℂ) * Real.pi * Complex.I) := by
                        simpa [mul_assoc] using hk'
                    _ = (k : ℂ) := by field_simp [h2piI]
                exact Complex.ofReal_injective hceq
              have hneg1 : (-1 : ℝ) <
                  (((p.val.edgeMult e₀ : ℤ) - (α e₀ : ℤ) : ℝ) / ((α e₀ : ℝ) + 1)) := by
                rw [lt_div_iff₀ (by positivity)]
                have h0 : (0 : ℝ) ≤ ((p.val.edgeMult e₀ : ℤ) : ℝ) := by positivity
                push_cast at h0 ⊢
                linarith
              have hlt0 : (((p.val.edgeMult e₀ : ℤ) - (α e₀ : ℤ) : ℝ) / ((α e₀ : ℝ) + 1)) < 0 := by
                rw [div_lt_iff₀ (by positivity), zero_mul, sub_lt_zero]
                exact_mod_cast he₀
              have hk_lt0 : k < 0 := by exact_mod_cast hdiv ▸ hlt0
              have hk_gt : -1 < k := by exact_mod_cast hdiv ▸ hneg1
              omega
            have hgeom := geom_sum_mul ω (α e₀ + 1)
            rw [hω_pow, sub_self] at hgeom
            have hsum0 : (∑ j ∈ Finset.range (α e₀ + 1), ω ^ j) = 0 :=
              (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hω_ne)
            exact hsum_pow.trans hsum0
          have hprod0 : (∏ e : BEdge, ∑ j : Fin (α e + 1),
              Complex.exp (((2 : ℝ) : ℂ) * Real.pi * Complex.I *
                (((p.val.edgeMult e : ℤ) - (α e : ℤ)) : ℂ) *
                  (j : ℂ) / ((α e : ℂ) + 1))) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ e₀) hzero
          rw [hprod0, mul_zero]
      have hsum_all : (∑ p : { p : G.PeriodicOrbit // G.orbitStepCount p = m + 1 },
            ∑ θ : Θ, (∏ e : BEdge, star (zθ θ e) ^ α e) *
              (((G.primLength p.val * G.scatteringWeight p.val : ℝ) : ℂ) *
                ∏ e : BEdge, zθ θ e ^ p.val.edgeMult e)) =
          ∑ p : { p : G.PeriodicOrbit // G.orbitStepCount p = m + 1 },
            if p.val.edgeMult = α then
              (Fintype.card Θ : ℂ) * ((G.primLength p.val * G.scatteringWeight p.val : ℝ) : ℂ)
            else 0 :=
        Finset.sum_congr rfl fun p _ ↦ hsum_orth p
      rw [hsum_all]
      have hfilter :
          (∑ p : { p : G.PeriodicOrbit // G.orbitStepCount p = m + 1 },
            if p.val.edgeMult = α then
              (Fintype.card Θ : ℂ) * ((G.primLength p.val * G.scatteringWeight p.val : ℝ) : ℂ)
            else 0) =
          (Fintype.card Θ : ℂ) * (G.orbitMultWeight α : ℂ) := by
        rw [← Finset.sum_filter]
        let _ : Fintype { p : G.PeriodicOrbit // p.edgeMult = α } :=
          @Fintype.ofFinite _ (G.finite_periodicOrbit_edgeMult_eq α)
        let eOrb : { p : { p : G.PeriodicOrbit // G.orbitStepCount p = m + 1 } //
              p ∈ Finset.univ.filter (fun p ↦ p.val.edgeMult = α) } ≃
            { p : G.PeriodicOrbit // p.edgeMult = α } :=
          { toFun := fun p ↦ ⟨p.val.val, (Finset.mem_filter.mp p.property).2⟩
            invFun := fun p ↦ ⟨⟨p.val, by rw [← p.val.sum_edgeMult, p.property, hm]⟩, by simp
                [p.property]⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        rw [← Finset.sum_coe_sort (Finset.univ.filter
          (fun p : { p : G.PeriodicOrbit // G.orbitStepCount p = m + 1 } ↦ p.val.edgeMult = α))]
        have hsum_eq :
            (∑ p : { p : { p : G.PeriodicOrbit // G.orbitStepCount p = m + 1 } //
                p ∈ Finset.univ.filter
                  (fun p : { p : G.PeriodicOrbit // G.orbitStepCount p = m + 1 } ↦
                    p.val.edgeMult = α) },
              (Fintype.card Θ : ℂ) *
                  ((G.primLength p.val.val * G.scatteringWeight p.val.val : ℝ) : ℂ)) =
            ∑ p : { p : G.PeriodicOrbit // p.edgeMult = α },
              (Fintype.card Θ : ℂ) * ((G.primLength p.val * G.scatteringWeight p.val : ℝ) : ℂ) :=
          Equiv.sum_comp eOrb
            (fun p : { p : G.PeriodicOrbit // p.edgeMult = α } ↦
              (Fintype.card Θ : ℂ) * ((G.primLength p.val * G.scatteringWeight p.val : ℝ) : ℂ))
        rw [hsum_eq, ← Finset.mul_sum]
        congr 1
        rw [orbitMultWeight_def]
        push_cast
        convert rfl
      rw [hfilter, ← mul_assoc, inv_mul_cancel₀ hcard_ne, one_mul]
    have hnorm : ‖(G.orbitMultWeight α : ℂ)‖ ≤ 2 * G.totalLen := by
      rw [← hdft, norm_mul, norm_inv, Complex.norm_natCast]
      have hsum_le : ‖∑ θ : Θ, (∏ e : BEdge, star (zθ θ e) ^ α e) *
            (G.lengthDiag * (G.diagProp (zθ θ) * G.scatteringMatrix) ^ (m + 1)).trace‖ ≤
          (Fintype.card Θ : ℝ) * (2 * G.totalLen) := by
        calc ‖∑ θ : Θ, (∏ e : BEdge, star (zθ θ e) ^ α e) *
              (G.lengthDiag * (G.diagProp (zθ θ) * G.scatteringMatrix) ^ (m + 1)).trace‖
            ≤ ∑ θ : Θ, ‖(∏ e : BEdge, star (zθ θ e) ^ α e) *
                (G.lengthDiag * (G.diagProp (zθ θ) * G.scatteringMatrix) ^ (m + 1)).trace‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _θ : Θ, 2 * G.totalLen := by
              refine Finset.sum_le_sum fun θ _ ↦ ?_
              rw [norm_mul]
              have hprod1 : ‖∏ e : BEdge, star (zθ θ e) ^ α e‖ = 1 := by
                rw [norm_prod]
                refine Finset.prod_eq_one fun e _ ↦ ?_
                rw [norm_pow, norm_star]
                have hz1 : ‖zθ θ e‖ = 1 := by
                  simp only [zθ]
                  rw [show (((2 : ℝ) : ℂ) * Real.pi * Complex.I * (θ e : ℂ) / ((α e : ℂ) + 1)) =
                    ((2 * Real.pi * (θ e : ℝ) / ((α e : ℝ) + 1) : ℝ) : ℂ) * Complex.I by
                      push_cast; ring]
                  exact Complex.norm_exp_ofReal_mul_I _
                rw [hz1, one_pow]
              rw [hprod1, one_mul]
              exact hM_norm θ
          _ = (Fintype.card Θ : ℝ) * (2 * G.totalLen) := by
              simp
      calc (Fintype.card Θ : ℝ)⁻¹ *
            ‖∑ θ : Θ, (∏ e : BEdge, star (zθ θ e) ^ α e) *
              (G.lengthDiag * (G.diagProp (zθ θ) * G.scatteringMatrix) ^ (m + 1)).trace‖
          ≤ (Fintype.card Θ : ℝ)⁻¹ * ((Fintype.card Θ : ℝ) * (2 * G.totalLen)) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hcard_pos.le)
        _ = 2 * G.totalLen := by
            rw [← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul]
    simpa [Complex.norm_real, Real.norm_eq_abs] using hnorm

end DiscreteFourierBound

end MetricGraph
