module

public import PaperLib.Analysis.MetricGraph.Gluing
public import PaperLib.Analysis.MetricGraph.PeriodicOrbit

import Mathlib.Tactic.Positivity

/-!
# Standard Kirchhoff Vertex Scattering, Minimal Orbit Length, and Canonical Periodic Orbits

This module develops standard Kirchhoff vertex scattering weights $S_V(p)$, the minimal periodic
orbit length $\ell_{\min}(\mathcal{G})$ (with loop-present and loop-free characterizations and
length-ball finiteness), and complete periodic-orbit classifications on the canonical segment graph
`segmentGraph L hL`, cycle graph `cycleGraph L hL`, and $2$-loop bouquet `bouquetGraph`:

1. **Standard Kirchhoff vertex scattering**: `MetricGraph.stepScattering`,
   `MetricGraph.scatteringWeight`, `MetricGraph.scatteringWeight_orbitIterate`, and
   `MetricGraph.abs_scatteringWeight_le_one`.
2. **Minimal orbit length and length-ball finiteness**: `MetricGraph.minOrbitLength`,
   `MetricGraph.finite_periodicOrbit_length_le`, `MetricGraph.exists_orbitLength_eq_minOrbitLength`,
   `MetricGraph.minOrbitLength_pos`, `MetricGraph.minOrbitLength_eq_iInf`,
   `MetricGraph.minOrbitLength_eq_min_of_exists_loop`, and
   `MetricGraph.minOrbitLength_eq_two_mul_iInf_of_no_loop`.
3. **Canonical periodic-orbit classifications**: `MetricGraph.segmentOrbit`,
   `MetricGraph.segmentOrbitEquiv`, `MetricGraph.minOrbitLength_segmentGraph`,
   `MetricGraph.cycleOrbitFwd`, `MetricGraph.cycleOrbitBwd`,
   `MetricGraph.scatteringWeight_cycleGraph_eq_zero`, `MetricGraph.minOrbitLength_cycleGraph`, and
   degree-$4$ negative scattering witness `MetricGraph.exists_bouquet_negative_scattering_witness`.

## Main declarations

- `MetricGraph.stepScattering`, `MetricGraph.scatteringWeight`,
  `MetricGraph.scatteringWeight_orbitIterate`, `MetricGraph.abs_scatteringWeight_le_one`
- `MetricGraph.minOrbitLength`, `MetricGraph.finite_periodicOrbit_length_le`,
  `MetricGraph.exists_orbitLength_eq_minOrbitLength`, `MetricGraph.minOrbitLength_pos`,
  `MetricGraph.minOrbitLength_eq_iInf`, `MetricGraph.minOrbitLength_eq_min_of_exists_loop`,
  `MetricGraph.minOrbitLength_eq_two_mul_iInf_of_no_loop`
- `MetricGraph.segmentOrbit`, `MetricGraph.segmentOrbitEquiv`,
  `MetricGraph.minOrbitLength_segmentGraph`, `MetricGraph.cycleOrbitFwd`,
  `MetricGraph.cycleOrbitBwd`, `MetricGraph.scatteringWeight_cycleGraph_eq_zero`,
  `MetricGraph.minOrbitLength_cycleGraph`, `MetricGraph.exists_cycleOrbit_backtrack_witness`,
  `MetricGraph.exists_bouquet_negative_scattering_witness`

## References

* Corentin Léna, Andrea Serio, *Concrete method for recovering the Euler characteristic of
  quantum graphs*, arXiv:2002.02911 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace MetricGraph

section ScatteringListHelpers
private lemma zip_rotate_one_distrib {α : Type*} (l : List α) (n : ℕ) :
    (l.rotate n).zip ((l.rotate n).rotate 1) = (l.zip (l.rotate 1)).rotate n := by
  rw [List.zip_eq_zipWith, List.zip_eq_zipWith, List.rotate_rotate, Nat.add_comm n 1,
    ← List.rotate_rotate]
  exact (List.zipWith_rotate_distrib Prod.mk l (l.rotate 1) n (List.length_rotate l 1).symm).symm

private lemma zip_append_rotate_one {α : Type*} (a : α) (ta tb : List α) :
    ((a :: ta) ++ (a :: tb)).zip (((a :: ta) ++ (a :: tb)).rotate 1) =
      (a :: ta).zip ((a :: ta).rotate 1) ++ (a :: tb).zip ((a :: tb).rotate 1) := by
  have h1 : ((a :: ta) ++ (a :: tb)).rotate 1 = (ta ++ [a]) ++ (tb ++ [a]) := by
    rw [List.cons_append, List.rotate_cons_succ, List.rotate_zero]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [h1, List.rotate_cons_succ, List.rotate_zero, List.rotate_cons_succ, List.rotate_zero]
  exact List.zip_append (by simp)

private lemma flatten_replicate_ne_nil {α : Type*} {l : List α} (hl : l ≠ []) :
    ∀ {m : ℕ}, 0 < m → (List.replicate m l).flatten ≠ []
  | 0, hm => absurd hm (Nat.lt_irrefl 0) | _ + 1, _ => by simp [hl]

private lemma flatten_replicate_cons_eq {α : Type*} (a : α) (ta : List α) :
    ∀ k : ℕ, ∃ tb : List α, (List.replicate (k + 1) (a :: ta)).flatten = a :: tb
  | 0 => ⟨ta, by simp⟩
  | k + 1 => ⟨ta ++ (List.replicate (k + 1) (a :: ta)).flatten, by simp [List.replicate_succ]⟩

private lemma zip_rotate_flatten_replicate {α : Type*} {l : List α} (hl : l ≠ []) :
    ∀ (k : ℕ), 0 < k →
      ((List.replicate k l).flatten).zip (((List.replicate k l).flatten).rotate 1) =
        (List.replicate k (l.zip (l.rotate 1))).flatten
  | 0, hk => absurd hk (Nat.lt_irrefl 0) | 1, _ => by simp
  | k + 2, _ => by
    have ih := zip_rotate_flatten_replicate hl (k + 1) (Nat.succ_pos k)
    rcases List.exists_cons_of_ne_nil hl with ⟨a, ta, rfl⟩
    obtain ⟨tb, htb⟩ := flatten_replicate_cons_eq a ta k
    rw [List.replicate_succ, List.flatten_cons, htb, zip_append_rotate_one, ← htb, ih]
    conv_rhs => rw [List.replicate_succ, List.flatten_cons]

private lemma prod_map_flatten_replicate {α : Type*} (f : α → ℝ) (l : List α) (m : ℕ) :
    (((List.replicate m l).flatten).map f).prod = (l.map f).prod ^ m := by
  induction m with
  | zero => simp
  | succ _ ih => rw [List.replicate_succ, List.flatten_cons, List.map_append, List.prod_append,
      ih, pow_succ']

private lemma replicate_singleton_eq_flatten {α : Type*} (x : α) :
    ∀ n : ℕ, List.replicate n x = (List.replicate n [x]).flatten
  | 0 => rfl
  | n + 1 => by rw [List.replicate_succ, List.replicate_succ, List.flatten_cons,
      List.singleton_append, replicate_singleton_eq_flatten x n]

private def adjPairs {α : Type*} : α → List α → List (α × α)
  | _, [] => [] | first, [x] => [(x, first)]
  | first, x :: y :: rest => (x, y) :: adjPairs first (y :: rest)

private lemma zip_append_singleton_eq_adjPairs {α : Type*} (first x : α) (rest : List α) :
    (x :: rest).zip (rest ++ [first]) = adjPairs first (x :: rest) := by
  induction rest generalizing x with
  | nil => rfl | cons y rest' ih => rw [List.cons_append, List.zip_cons_cons, ih y]; rfl

private lemma zip_rotate_one_eq_adjPairs {α : Type*} (a : α) (tl : List α) :
    (a :: tl).zip ((a :: tl).rotate 1) = adjPairs a (a :: tl) := by
  rw [List.rotate_cons_succ, List.rotate_zero]; exact zip_append_singleton_eq_adjPairs a a tl

private lemma prod_abs_le_one (l : List ℝ) (h : ∀ x ∈ l, |x| ≤ 1) : |l.prod| ≤ 1 := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.prod_cons, abs_mul]; have ha := h a (by simp)
    have htl := ih fun x hx ↦ h x (by simp [hx]); nlinarith [abs_nonneg a, abs_nonneg tl.prod]

end ScatteringListHelpers

section StandardScatteringSection
variable {V BEdge : Type*}

section StandardScattering

variable (G : MetricGraph V BEdge Empty)

/-- Standard Kirchhoff vertex scattering entry for consecutive steps `s₁, s₂` meeting at
`v := G.stepSrc s₂`: `(2 : ℝ) / G.vertexDegree v - 1` on a turnback (`s₁.1 = s₂.1 ∧ s₁.2 = !s₂.2`)
and `(2 : ℝ) / G.vertexDegree v` otherwise. -/
noncomputable def stepScattering (s₁ s₂ : BEdge × Bool) : ℝ := by
  classical
  exact if s₁.1 = s₂.1 ∧ s₁.2 = !s₂.2 then
    (2 : ℝ) / (G.vertexDegree (G.stepSrc s₂) : ℝ) - 1
  else (2 : ℝ) / (G.vertexDegree (G.stepSrc s₂) : ℝ)

lemma stepScattering_eq_of_turnback {s₁ s₂ : BEdge × Bool} (h : s₁.1 = s₂.1 ∧ s₁.2 = !s₂.2) :
    G.stepScattering s₁ s₂ = (2 : ℝ) / (G.vertexDegree (G.stepSrc s₂) : ℝ) - 1 := by
  unfold stepScattering; simp [h]

lemma stepScattering_eq_of_not_turnback {s₁ s₂ : BEdge × Bool}
    (h : ¬ (s₁.1 = s₂.1 ∧ s₁.2 = !s₂.2)) :
    G.stepScattering s₁ s₂ = (2 : ℝ) / (G.vertexDegree (G.stepSrc s₂) : ℝ) := by
  unfold stepScattering; simp [h]

/-- Characterization of `G.stepScattering` via `HEq` of `stepExitHalfEdge` and
`stepEntryHalfEdge` for meeting steps (`G.stepTgt s₁ = G.stepSrc s₂`). -/
theorem stepScattering_eq_ite_heq {s₁ s₂ : BEdge × Bool} (h : G.stepTgt s₁ = G.stepSrc s₂)
    [Decidable (HEq (G.stepExitHalfEdge s₁) (G.stepEntryHalfEdge s₂))] :
    G.stepScattering s₁ s₂ =
      if HEq (G.stepExitHalfEdge s₁) (G.stepEntryHalfEdge s₂) then
        (2 : ℝ) / (G.vertexDegree (G.stepSrc s₂) : ℝ) - 1
      else (2 : ℝ) / (G.vertexDegree (G.stepSrc s₂) : ℝ) := by
  split_ifs with hh
  · exact G.stepScattering_eq_of_turnback ((heq_stepExitHalfEdge_stepEntryHalfEdge_iff G h).mp hh)
  · exact G.stepScattering_eq_of_not_turnback
      (mt (heq_stepExitHalfEdge_stepEntryHalfEdge_iff G h).mpr hh)

/-- Standard vertex scattering weight $S_V(p)$ of a periodic orbit `p`. -/
@[expose] noncomputable def scatteringWeight (p : G.PeriodicOrbit) : ℝ :=
  Quotient.liftOn p
    (fun c ↦ ((c.steps.zip (c.steps.rotate 1)).map (fun q ↦ G.stepScattering q.1 q.2)).prod)
    fun c₁ c₂ h ↦ by
      obtain ⟨n, hn⟩ := h; rw [← hn, zip_rotate_one_distrib, List.map_rotate]
      exact ((List.rotate_perm _ n).prod_eq).symm

@[simp, grind =] lemma scatteringWeight_mk (c : G.ClosedStepList) :
    G.scatteringWeight (PeriodicOrbit.mk c) =
      ((c.steps.zip (c.steps.rotate 1)).map (fun q ↦ G.stepScattering q.1 q.2)).prod := rfl

/-- Scattering weight is multiplicative under orbit repetition: $S_V(p^m) = S_V(p)^m$. -/
@[simp, grind =] theorem scatteringWeight_orbitIterate (p : G.PeriodicOrbit) (m : ℕ)
    (hm : 0 < m) : G.scatteringWeight (G.orbitIterate p m hm) = G.scatteringWeight p ^ m := by
  induction p with | h c =>
  rw [orbitIterate_mk, scatteringWeight_mk, scatteringWeight_mk, ClosedStepList.iterate_steps,
    zip_rotate_flatten_replicate c.nonempty m hm, prod_map_flatten_replicate]

/-- Each local standard scattering entry has absolute value at most `1` on meeting steps in a
finite-edge rayless graph. -/
theorem abs_stepScattering_le_one [Finite BEdge] {s₁ s₂ : BEdge × Bool}
    (h : G.stepTgt s₁ = G.stepSrc s₂) : |G.stepScattering s₁ s₂| ≤ 1 := by
  let v := G.stepSrc s₂
  have hin : Nonempty (G.IncidHalfEdge v) := ⟨G.stepEntryHalfEdge s₂⟩
  have hpos : 0 < G.vertexDegree v := by rw [vertexDegree_def]; exact Nat.card_pos
  rcases Nat.eq_or_lt_of_le hpos with h1 | hgt1
  · have hdeg1 : G.vertexDegree v = 1 := h1.symm
    have hsub : Subsingleton (G.IncidHalfEdge v) := by
      rw [vertexDegree_def, Nat.card_eq_one_iff_exists] at hdeg1
      rcases hdeg1 with ⟨x, hx⟩; exact ⟨fun y z ↦ (hx y).trans (hx z).symm⟩
    have hturn : s₁.1 = s₂.1 ∧ s₁.2 = !s₂.2 := by
      rw [← heq_stepExitHalfEdge_stepEntryHalfEdge_iff G h]
      let e₁ : G.IncidHalfEdge v := cast (congrArg G.IncidHalfEdge h) (G.stepExitHalfEdge s₁)
      exact (cast_heq _ _).symm.trans (heq_of_eq (Subsingleton.elim e₁ (G.stepEntryHalfEdge s₂)))
    rw [G.stepScattering_eq_of_turnback hturn, hdeg1]; norm_num
  · have hd2 : (2 : ℝ) ≤ (G.vertexDegree v : ℝ) := by exact_mod_cast hgt1
    have hfrac_nonneg : 0 ≤ (2 : ℝ) / (G.vertexDegree v : ℝ) := by positivity
    have hfrac_le_one : (2 : ℝ) / (G.vertexDegree v : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hd2
    by_cases hturn : s₁.1 = s₂.1 ∧ s₁.2 = !s₂.2
    · rw [G.stepScattering_eq_of_turnback hturn]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [G.stepScattering_eq_of_not_turnback hturn]; exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Global standard scattering bound: `|G.scatteringWeight p| ≤ 1` whenever `BEdge` is finite. -/
theorem abs_scatteringWeight_le_one [Finite BEdge] (p : G.PeriodicOrbit) :
    |G.scatteringWeight p| ≤ 1 := by
  induction p with | h c =>
  rw [scatteringWeight_mk]; refine prod_abs_le_one _ fun x hx ↦ ?_
  rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩; exact G.abs_stepScattering_le_one (c.isClosed q hq)
end StandardScattering
end StandardScatteringSection

/-! ### 5. Minimal Orbit Length, Length-Ball Finiteness, and Loop/Edge Minimum Formulas -/

section MinOrbitLength
variable {V BEdge : Type*}
/-- Minimal periodic-orbit length $\ell_{\min}(\mathcal{G}) := \inf_{p \in \mathcal{P}} \ell(p)$. -/
@[expose] noncomputable def minOrbitLength (G : MetricGraph V BEdge Empty) : ℝ :=
  sInf (Set.range G.orbitLength)

lemma minOrbitLength_def (G : MetricGraph V BEdge Empty) :
    G.minOrbitLength = sInf (Set.range G.orbitLength) := rfl

theorem bddBelow_range_orbitLength (G : MetricGraph V BEdge Empty) :
    BddBelow (Set.range G.orbitLength) := ⟨0, by rintro _ ⟨p, rfl⟩; exact (G.orbitLength_pos p).le⟩

theorem minOrbitLength_le (G : MetricGraph V BEdge Empty) (p : G.PeriodicOrbit) :
    G.minOrbitLength ≤ G.orbitLength p := csInf_le G.bddBelow_range_orbitLength ⟨p, rfl⟩

/-- On any rayless metric graph with finitely many bounded edges, there are only finitely many
periodic orbits of length at most `R`. -/
theorem finite_periodicOrbit_length_le [Finite BEdge] (G : MetricGraph V BEdge Empty) (R : ℝ) :
    Finite { p : G.PeriodicOrbit // G.orbitLength p ≤ R } := by
  obtain ⟨ℓ₀, hℓ₀, hle⟩ := G.hasPosInfEdgeLen_of_finite
  obtain ⟨N, hN⟩ := exists_nat_gt (R / ℓ₀)
  have hstep_bound : ∀ c : G.ClosedStepList, c.length ≤ R → c.steps.length ≤ N := fun c hc ↦ by
    have hmul : (c.steps.length : ℝ) * ℓ₀ ≤ c.length := by
      rw [ClosedStepList.length_def]
      suffices h : ∀ l : List (BEdge × Bool),
          (l.map (fun s ↦ G.edgeLen s.1)).sum ≥ (l.length : ℝ) * ℓ₀ from h c.steps
      intro l; induction l with
      | nil => simp
      | cons s _ ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        linarith [hle s.1]
    exact_mod_cast (lt_of_le_of_lt ((le_div_iff₀ hℓ₀).mpr (hmul.trans hc)) hN).le
  let f : { p : G.PeriodicOrbit // G.orbitLength p ≤ R } →
      (Fin (N + 1) → Option (BEdge × Bool)) :=
    fun p i ↦ (Quotient.out (p.val : Quotient (closedStepListSetoid G))).steps[i.val]?
  refine Finite.of_injective f fun p₁ p₂ heq ↦ Subtype.ext ?_
  let q₁ : Quotient (closedStepListSetoid G) := p₁.val
  let q₂ : Quotient (closedStepListSetoid G) := p₂.val
  have hq1 : PeriodicOrbit.mk q₁.out = p₁.val := Quotient.out_eq q₁
  have hq2 : PeriodicOrbit.mk q₂.out = p₂.val := Quotient.out_eq q₂
  have hl1 : q₁.out.steps.length ≤ N :=
      hstep_bound _ (by rw [← orbitLength_mk, hq1]; exact p₁.property)
  have hl2 : q₂.out.steps.length ≤ N :=
      hstep_bound _ (by rw [← orbitLength_mk, hq2]; exact p₂.property)
  have hsteps : q₁.out.steps = q₂.out.steps := List.ext_getElem? fun i ↦ by
    by_cases hi : i < N + 1
    · exact congrFun heq ⟨i, hi⟩
    · rw [List.getElem?_eq_none (hl1.trans (by omega)),
        List.getElem?_eq_none (hl2.trans (by omega))]
  rw [← hq1, ← hq2]; exact congrArg PeriodicOrbit.mk (ClosedStepList.ext hsteps)

/-- In a nonempty finite-edge rayless metric graph, `G.minOrbitLength` is attained by a periodic
orbit. -/
theorem exists_orbitLength_eq_minOrbitLength [Finite BEdge] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) :
    ∃ p : G.PeriodicOrbit, G.orbitLength p = G.minOrbitLength := by
  let p₀ : G.PeriodicOrbit := Classical.arbitrary G.PeriodicOrbit; let R := G.orbitLength p₀
  have hfin := G.finite_periodicOrbit_length_le R
  let _ := Fintype.ofFinite { p : G.PeriodicOrbit // G.orbitLength p ≤ R }
  let S : Finset ℝ := Finset.univ.image fun x : { p : G.PeriodicOrbit // G.orbitLength p ≤ R } ↦
    G.orbitLength x.val
  have hS_ne : S.Nonempty :=
    ⟨G.orbitLength p₀, Finset.mem_image.mpr ⟨⟨p₀, le_rfl⟩, Finset.mem_univ _, rfl⟩⟩
  let m := S.min' hS_ne
  rcases Finset.mem_image.mp (Finset.min'_mem S hS_ne) with ⟨⟨p₁, _⟩, _, hp₁⟩
  have hm_le_R : m ≤ R :=
    Finset.min'_le S R (Finset.mem_image.mpr ⟨⟨p₀, le_rfl⟩, Finset.mem_univ _, rfl⟩)
  have hmin : G.minOrbitLength = m := by
    refine le_antisymm ?_ (le_csInf (Set.range_nonempty _) ?_)
    · rw [← show G.orbitLength p₁ = m from hp₁]; exact G.minOrbitLength_le p₁
    · rintro _ ⟨p, rfl⟩; by_cases hp : G.orbitLength p ≤ R
      · exact Finset.min'_le S _ (Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_univ _, rfl⟩)
      · exact hm_le_R.trans (not_le.mp hp).le
  exact ⟨p₁, hp₁.trans hmin.symm⟩

/-- In a nonempty finite-edge rayless metric graph, `0 < G.minOrbitLength`. -/
theorem minOrbitLength_pos [Finite BEdge] [Nonempty BEdge] (G : MetricGraph V BEdge Empty) :
    0 < G.minOrbitLength := by
  obtain ⟨p, hp⟩ := G.exists_orbitLength_eq_minOrbitLength; exact hp ▸ G.orbitLength_pos p

/-- **Minimal orbit length master formula**: on a nonempty finite-edge rayless metric
graph, $\ell_{\min}(\mathcal{G}) = \inf_{e} (\text{if } \mathrm{src}(e) = \mathrm{tgt}(e)
\text{ then } \ell_e \text{ else } 2\ell_e)$. -/
theorem minOrbitLength_eq_iInf [Finite BEdge] [Nonempty BEdge] (G : MetricGraph V BEdge Empty) :
    G.minOrbitLength =
      ⨅ e : BEdge, by classical
        exact if G.src e = G.tgt e then G.edgeLen e else 2 * G.edgeLen e := by
  classical
  let f : BEdge → ℝ := fun e ↦ if G.src e = G.tgt e then G.edgeLen e else 2 * G.edgeLen e
  have hbdd : BddBelow (Set.range f) := (Set.finite_range f).bddBelow
  refine le_antisymm (le_ciInf fun e ↦ ?_) (le_csInf (Set.range_nonempty _) ?_)
  · by_cases hloop : G.src e = G.tgt e
    · simpa [f, hloop] using
        G.minOrbitLength_le (PeriodicOrbit.mk (ClosedStepList.singleLoop G e hloop false))
    · simpa [f, hloop] using G.minOrbitLength_le (PeriodicOrbit.mk (ClosedStepList.backtrack G e))
  · rintro _ ⟨p, rfl⟩; induction p with | h c =>
    rcases List.exists_cons_of_ne_nil c.nonempty with ⟨s₀, rest, hsteps⟩
    cases rest with
    | nil =>
      have hself : G.src s₀.1 = G.tgt s₀.1 := by
        rcases s₀ with ⟨e₀, b₀⟩
        have hcl := c.isClosed ((e₀, b₀), (e₀, b₀)) (by simp [hsteps])
        cases b₀ with | false => exact hcl.symm | true => exact hcl
      have hlen : c.length = f s₀.1 := by simp [ClosedStepList.length_def, hsteps, f, hself]
      rw [orbitLength_mk, hlen]; exact ciInf_le hbdd s₀.1
    | cons s₁ rest' =>
      have hlen_ge : G.edgeLen s₀.1 + G.edgeLen s₁.1 ≤ c.length := by
        rw [ClosedStepList.length_def, hsteps]; simp only [List.map_cons, List.sum_cons]
        linarith [List.sum_nonneg (l := rest'.map fun x ↦ G.edgeLen x.1) fun x hx ↦ by
          rcases List.mem_map.mp hx with ⟨y, _, rfl⟩; exact (G.edgeLen_pos y.1).le]
      rw [orbitLength_mk]
      by_cases h0 : G.src s₀.1 = G.tgt s₀.1
      · have hle0 := ciInf_le hbdd s₀.1; simp only [f, h0, ↓reduceIte] at hle0
        linarith [(G.edgeLen_pos s₁.1).le]
      · by_cases h1 : G.src s₁.1 = G.tgt s₁.1
        · have hle1 := ciInf_le hbdd s₁.1; simp only [f, h1, ↓reduceIte] at hle1
          linarith [(G.edgeLen_pos s₀.1).le]
        · have hle0 : ⨅ e, f e ≤ 2 * G.edgeLen s₀.1 := by simpa [f, h0] using ciInf_le hbdd s₀.1
          have hle1 : ⨅ e, f e ≤ 2 * G.edgeLen s₁.1 := by simpa [f, h1] using ciInf_le hbdd s₁.1
          linarith

/-- **Minimal orbit length (loop-present split)**: when `G` has at least one self-loop,
$\ell_{\min}(\mathcal{G}) = \min\bigl(\inf_{\mathrm{loop}} \ell_e,\; 2 \inf_e \ell_e\bigr)$. -/
theorem minOrbitLength_eq_min_of_exists_loop [Finite BEdge] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (hex : ∃ e : BEdge, G.src e = G.tgt e) :
    G.minOrbitLength =
      min (⨅ e : { e : BEdge // G.src e = G.tgt e }, G.edgeLen e.val)
        (2 * ⨅ e : BEdge, G.edgeLen e) := by
  classical
  rw [G.minOrbitLength_eq_iInf]
  let f : BEdge → ℝ := fun e ↦ if G.src e = G.tgt e then G.edgeLen e else 2 * G.edgeLen e
  have hbdd_f : BddBelow (Set.range f) := (Set.finite_range f).bddBelow
  have hbdd_loop : BddBelow (Set.range fun e : { e : BEdge // G.src e = G.tgt e } ↦
    G.edgeLen e.val) := (Set.finite_range _).bddBelow
  have hbdd_all : BddBelow (Set.range G.edgeLen) := (Set.finite_range G.edgeLen).bddBelow
  refine le_antisymm (le_min ?_ ?_) (le_ciInf fun e ↦ ?_)
  · exact le_csInf ⟨_, ⟨⟨hex.choose, hex.choose_spec⟩, rfl⟩⟩ fun _ ⟨e, he⟩ ↦
      he ▸ by simpa [f, e.property] using ciInf_le hbdd_f e.val
  · have hhalf : (⨅ e, f e) / 2 ≤ ⨅ e, G.edgeLen e := le_ciInf fun e ↦ by
      have hfe := ciInf_le hbdd_f e
      have h2 : f e ≤ 2 * G.edgeLen e := by
        dsimp [f]; split_ifs
        · linarith [(G.edgeLen_pos e).le]
        · exact le_rfl
      linarith
    linarith
  · by_cases he : G.src e = G.tgt e
    · simp only [he, ↓reduceIte]; exact (min_le_left _ _).trans (ciInf_le hbdd_loop ⟨e, he⟩)
    · simp only [he, ↓reduceIte]; exact (min_le_right _ _).trans (by linarith [ciInf_le hbdd_all e])

/-- **Minimal orbit length (loop-free split)**: when `G` has no self-loops,
$\ell_{\min}(\mathcal{G}) = 2 \inf_e \ell_e$. -/
theorem minOrbitLength_eq_two_mul_iInf_of_no_loop [Finite BEdge] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (hno : ∀ e : BEdge, G.src e ≠ G.tgt e) :
    G.minOrbitLength = 2 * ⨅ e : BEdge, G.edgeLen e := by
  classical
  refine G.minOrbitLength_eq_iInf.trans
    ((iInf_congr (g := fun e ↦ 2 * G.edgeLen e) fun e ↦ by simp [hno e]).trans ?_)
  have hbdd2 : BddBelow (Set.range fun e : BEdge ↦ 2 * G.edgeLen e) :=
    (Set.finite_range _).bddBelow
  have hbdd1 : BddBelow (Set.range G.edgeLen) := (Set.finite_range _).bddBelow
  refine le_antisymm ?_ (le_ciInf fun e ↦ by linarith [ciInf_le hbdd1 e])
  have hhalf : (⨅ e : BEdge, 2 * G.edgeLen e) / 2 ≤ ⨅ e : BEdge, G.edgeLen e :=
    le_ciInf fun e ↦ by linarith [ciInf_le hbdd2 e]
  linarith

end MinOrbitLength

/-! ### 6. Canonical Periodic-Orbit Classifications on `segmentGraph` and `cycleGraph` -/

section CanonicalOrbits

section SegmentOrbits

variable (L : ℝ) (hL : 0 < L)

@[simp, grind =] theorem segmentGraph_vertexDegree (v : Bool) :
    (segmentGraph L hL).vertexDegree v = 1 := by
  rw [vertexDegree_eq_card_filter_add]; cases v <;> simp

private lemma segmentGraph_closedStepList_eq_flatten :
    ∀ (n : ℕ) (l : List (PUnit.{1} × Bool)),
      l.length ≤ n → l ≠ [] → l.head? = some ((), false) →
      (∀ p ∈ l.zip (l.rotate 1),
        (segmentGraph L hL).stepTgt p.1 = (segmentGraph L hL).stepSrc p.2) →
      ∃ m : ℕ, 0 < m ∧ l = (List.replicate m [((), false), ((), true)]).flatten
  | 0, l, hn, hl, _, _ => absurd (Nat.eq_zero_of_le_zero hn) (List.length_pos_of_ne_nil hl).ne'
  | n + 1, l, hn, hl, hhead, hclosed => by
    rcases l with _ | ⟨⟨⟨⟩, b⟩, rest⟩; · exact absurd rfl hl
    have hb : b = false := by simpa using hhead
    subst hb
    rcases rest with _ | ⟨⟨⟨⟩, b₁⟩, rest₁⟩
    · have h := hclosed (((), false), ((), false)) (by simp); simp at h
    · have hb₁ : b₁ = true := by
        have h := hclosed (((), false), ((), b₁)) (by simp [List.rotate_cons_succ])
        cases b₁ with | false => simp at h | true => rfl
      subst hb₁
      rcases rest₁ with _ | ⟨⟨⟨⟩, b₂⟩, rest₂⟩
      · exact ⟨1, Nat.one_pos, rfl⟩
      · have hb₂ : b₂ = false := by
          have h := hclosed (((), true), ((), b₂)) (by simp [List.rotate_cons_succ])
          cases b₂ with | false => rfl | true => simp at h
        subst hb₂
        have hclosed_sub : ∀ p ∈ (((), false) :: rest₂).zip ((((), false) :: rest₂).rotate 1),
            (segmentGraph L hL).stepTgt p.1 = (segmentGraph L hL).stepSrc p.2 := by
          rw [zip_rotate_one_eq_adjPairs]; intro p hp; apply hclosed p
          rw [zip_rotate_one_eq_adjPairs]; simp only [adjPairs, List.mem_cons]
          exact Or.inr (Or.inr hp)
        obtain ⟨m, hm, hm_eq⟩ := segmentGraph_closedStepList_eq_flatten n (((), false) :: rest₂)
          (by simp only [List.length_cons] at hn ⊢; omega) (List.cons_ne_nil _ _) rfl hclosed_sub
        exact ⟨m + 1, Nat.succ_pos m, by rw [List.replicate_succ, List.flatten_cons, ← hm_eq]; rfl⟩

private def segmentStepList : (segmentGraph L hL).ClosedStepList where
  steps := [((), false), ((), true)]
  nonempty := List.cons_ne_nil _ _
  isClosed p hp := by
    simp only [List.rotate_cons_succ, List.rotate_zero, List.cons_append, List.nil_append,
      List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> rfl

/-- The `m`-fold periodic orbit (`m > 0`) on `segmentGraph L hL`. -/
def segmentOrbit (m : ℕ) (hm : 0 < m) : (segmentGraph L hL).PeriodicOrbit :=
  PeriodicOrbit.mk ((segmentStepList L hL).iterate m hm)

private lemma segmentOrbit_eq_iterate (m : ℕ) (hm : 0 < m) :
    segmentOrbit L hL m hm =
      (segmentGraph L hL).orbitIterate (segmentOrbit L hL 1 Nat.one_pos) m hm := by
  simp [segmentOrbit]

@[simp, grind =] theorem orbitStepCount_segmentOrbit (m : ℕ) (hm : 0 < m) :
    (segmentGraph L hL).orbitStepCount (segmentOrbit L hL m hm) = 2 * m := by
  simp [segmentOrbit, segmentStepList, ClosedStepList.stepCount_def, Nat.mul_comm]

@[simp, grind =] theorem orbitLength_segmentOrbit (m : ℕ) (hm : 0 < m) :
    (segmentGraph L hL).orbitLength (segmentOrbit L hL m hm) = 2 * (m : ℝ) * L := by
  rw [segmentOrbit_eq_iterate, orbitLength_orbitIterate, segmentOrbit, ClosedStepList.iterate_one,
    orbitLength_mk, ClosedStepList.length_def]
  simp only [segmentStepList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    segmentGraph_edgeLen, add_zero]; ring

@[simp, grind =] theorem takePrim_segmentOrbit (m : ℕ) (hm : 0 < m) :
    (segmentGraph L hL).takePrim (segmentOrbit L hL m hm) = segmentOrbit L hL 1 Nat.one_pos := by
  rw [segmentOrbit_eq_iterate, takePrim_orbitIterate, segmentOrbit, ClosedStepList.iterate_one]
  exact (segmentGraph L hL).takePrim_mk_of_stepCount_eq_two rfl (by simp [segmentStepList])

@[simp, grind =] theorem primLength_segmentOrbit (m : ℕ) (hm : 0 < m) :
    (segmentGraph L hL).primLength (segmentOrbit L hL m hm) = 2 * L := by
  rw [primLength_def, takePrim_segmentOrbit, orbitLength_segmentOrbit]; simp

@[simp, grind =] theorem repetitionCount_segmentOrbit (m : ℕ) (hm : 0 < m) :
    (segmentGraph L hL).repetitionCount (segmentOrbit L hL m hm) = m := by
  have h := (segmentGraph L hL).orbitLength_eq_repetitionCount_mul_primLength
    (segmentOrbit L hL m hm)
  rw [orbitLength_segmentOrbit, primLength_segmentOrbit] at h
  exact_mod_cast (by nlinarith :
    ((segmentGraph L hL).repetitionCount (segmentOrbit L hL m hm) : ℝ) = (m : ℝ))

@[simp, grind =] theorem scatteringWeight_segmentOrbit (m : ℕ) (hm : 0 < m) :
    (segmentGraph L hL).scatteringWeight (segmentOrbit L hL m hm) = 1 := by
  rw [segmentOrbit_eq_iterate, scatteringWeight_orbitIterate]
  suffices hbase : (segmentGraph L hL).scatteringWeight (segmentOrbit L hL 1 Nat.one_pos) = 1 by
    rw [hbase, one_pow]
  rw [segmentOrbit, ClosedStepList.iterate_one, scatteringWeight_mk]
  have hs1 : (segmentGraph L hL).stepScattering ((), false) ((), true) = 1 := by
    rw [(segmentGraph L hL).stepScattering_eq_of_turnback (s₁ := ((), false)) (s₂ := ((), true))
      ⟨rfl, rfl⟩]; simp [stepSrc_true, segmentGraph_tgt, segmentGraph_vertexDegree]; norm_num
  have hs2 : (segmentGraph L hL).stepScattering ((), true) ((), false) = 1 := by
    rw [(segmentGraph L hL).stepScattering_eq_of_turnback (s₁ := ((), true)) (s₂ := ((), false))
      ⟨rfl, rfl⟩]; simp [stepSrc_false, segmentGraph_src, segmentGraph_vertexDegree]; norm_num
  simp [segmentStepList, hs1, hs2]

theorem segmentOrbit_inj {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    segmentOrbit L hL m₁ hm₁ = segmentOrbit L hL m₂ hm₂ ↔ m₁ = m₂ :=
  ⟨fun h ↦ by
     have hcnt := congrArg (segmentGraph L hL).orbitStepCount h
     simp only [orbitStepCount_segmentOrbit] at hcnt; omega,
   fun h ↦ by subst h; rfl⟩

theorem exists_eq_segmentOrbit (p : (segmentGraph L hL).PeriodicOrbit) :
    ∃ m hm, p = segmentOrbit L hL m hm := by
  induction p with | h c =>
  rcases List.exists_cons_of_ne_nil c.nonempty with ⟨⟨⟨⟩, b⟩, tl, htl⟩
  cases b with
  | false =>
    obtain ⟨m, hm, hsteps⟩ := segmentGraph_closedStepList_eq_flatten L hL c.steps.length
      c.steps le_rfl c.nonempty (by simp [htl]) c.isClosed
    exact ⟨m, hm, by rw [segmentOrbit, PeriodicOrbit.mk_eq_mk_iff, ClosedStepList.iterate_steps,
      segmentStepList, ← hsteps]⟩
  | true =>
    have hrot : (c.rotate 1).steps.head? = some ((), false) := by
      rcases tl with _ | ⟨⟨⟨⟩, b₁⟩, tl'⟩
      · have h := c.isClosed (((), true), ((), true)) (by simp [htl]); simp at h
      · have hb₁ : b₁ = false := by
          have h := c.isClosed (((), true), ((), b₁)) (by simp [htl, List.rotate_cons_succ])
          cases b₁ with | false => rfl | true => simp at h
        subst hb₁; simp [htl]
    obtain ⟨m, hm, hsteps⟩ := segmentGraph_closedStepList_eq_flatten L hL (c.rotate 1).steps.length
      (c.rotate 1).steps le_rfl (c.rotate 1).nonempty hrot (c.rotate 1).isClosed
    exact ⟨m, hm, by rw [← PeriodicOrbit.mk_rotate c 1, segmentOrbit, PeriodicOrbit.mk_eq_mk_iff,
      ClosedStepList.iterate_steps, segmentStepList, ← hsteps]⟩

/-- Canonical bijection `ℕ+ ≃ (segmentGraph L hL).PeriodicOrbit`. -/
@[expose] noncomputable def segmentOrbitEquiv : ℕ+ ≃ (segmentGraph L hL).PeriodicOrbit where
  toFun m := segmentOrbit L hL m m.pos
  invFun p := ⟨(exists_eq_segmentOrbit L hL p).choose,
    (exists_eq_segmentOrbit L hL p).choose_spec.choose⟩
  left_inv m := Subtype.ext ((segmentOrbit_inj L hL _ m.pos).mp
    (exists_eq_segmentOrbit L hL (segmentOrbit L hL m m.pos)).choose_spec.choose_spec.symm)
  right_inv p := (exists_eq_segmentOrbit L hL p).choose_spec.choose_spec.symm

@[simp, grind =] lemma segmentOrbitEquiv_apply (m : ℕ+) :
    segmentOrbitEquiv L hL m = segmentOrbit L hL m m.pos := rfl

@[simp, grind =] theorem minOrbitLength_segmentGraph :
    (segmentGraph L hL).minOrbitLength = 2 * L := by
  rw [(segmentGraph L hL).minOrbitLength_eq_two_mul_iInf_of_no_loop (fun e ↦ by simp)]
  rw [iInf_congr (fun e : PUnit.{1} ↦ segmentGraph_edgeLen L hL e), ciInf_const]
end SegmentOrbits

section CycleOrbits
variable (L : ℝ) (hL : 0 < L)
@[simp, grind =] theorem cycleGraph_vertexDegree : (cycleGraph L hL).vertexDegree () = 2 := by
  rw [vertexDegree_eq_card_filter_add]; simp

private def cycleStepList (b : Bool) : (cycleGraph L hL).ClosedStepList where
  steps := [((0 : Fin 1), b)]; nonempty := List.cons_ne_nil _ _
  isClosed p hp := by
    simp only [List.rotate_singleton, List.zip_cons_cons, List.zip_nil_right,
      List.mem_singleton] at hp
    subst hp; cases b <;> rfl

/-- Forward `m`-fold periodic orbit (`m > 0`) on `cycleGraph L hL`. -/
def cycleOrbitFwd (m : ℕ) (hm : 0 < m) : (cycleGraph L hL).PeriodicOrbit :=
  PeriodicOrbit.mk ((cycleStepList L hL false).iterate m hm)

/-- Backward `m`-fold periodic orbit (`m > 0`) on `cycleGraph L hL`. -/
def cycleOrbitBwd (m : ℕ) (hm : 0 < m) : (cycleGraph L hL).PeriodicOrbit :=
  PeriodicOrbit.mk ((cycleStepList L hL true).iterate m hm)

private lemma cycleOrbit_stepCount (b : Bool) (m : ℕ) (hm : 0 < m) :
    (cycleGraph L hL).orbitStepCount (PeriodicOrbit.mk ((cycleStepList L hL b).iterate m hm)) =
      m := by simp [cycleStepList, ClosedStepList.stepCount_def]

private lemma cycleOrbit_length (b : Bool) (m : ℕ) (hm : 0 < m) :
    (cycleGraph L hL).orbitLength (PeriodicOrbit.mk ((cycleStepList L hL b).iterate m hm)) =
      (m : ℝ) * L := by simp [cycleStepList, ClosedStepList.length_def]

private lemma cycleOrbit_takePrim (b : Bool) (m : ℕ) (hm : 0 < m) :
    (cycleGraph L hL).takePrim (PeriodicOrbit.mk ((cycleStepList L hL b).iterate m hm)) =
      PeriodicOrbit.mk ((cycleStepList L hL b).iterate 1 Nat.one_pos) := by
  have h1 : PeriodicOrbit.mk ((cycleStepList L hL b).iterate m hm) =
      (cycleGraph L hL).orbitIterate (PeriodicOrbit.mk (cycleStepList L hL b)) m hm := rfl
  rw [h1, takePrim_orbitIterate, ClosedStepList.iterate_one]
  exact (cycleGraph L hL).takePrim_mk_of_stepCount_eq_one rfl

private lemma cycleOrbit_repetitionCount (b : Bool) (m : ℕ) (hm : 0 < m) :
    (cycleGraph L hL).repetitionCount (PeriodicOrbit.mk ((cycleStepList L hL b).iterate m hm)) =
      m := by
  let p := PeriodicOrbit.mk ((cycleStepList L hL b).iterate m hm)
  have h := (cycleGraph L hL).orbitLength_eq_repetitionCount_mul_primLength p
  have hlen : (cycleGraph L hL).orbitLength p = (m : ℝ) * L := cycleOrbit_length L hL b m hm
  have hprim : (cycleGraph L hL).primLength p = L := by
    rw [primLength_def, cycleOrbit_takePrim, ClosedStepList.iterate_one, orbitLength_mk]
    simp [cycleStepList, ClosedStepList.length_def]
  rw [hlen, hprim] at h
  exact_mod_cast (by nlinarith : ((cycleGraph L hL).repetitionCount p : ℝ) = m)

private lemma cycleOrbit_scatteringWeight (b : Bool) (m : ℕ) (hm : 0 < m) :
    (cycleGraph L hL).scatteringWeight (PeriodicOrbit.mk ((cycleStepList L hL b).iterate m hm)) =
      1 := by
  have h1 : PeriodicOrbit.mk ((cycleStepList L hL b).iterate m hm) =
      (cycleGraph L hL).orbitIterate (PeriodicOrbit.mk (cycleStepList L hL b)) m hm := rfl
  rw [h1, scatteringWeight_orbitIterate]
  suffices hbase : (cycleGraph L hL).scatteringWeight (PeriodicOrbit.mk (cycleStepList L hL b)) =
      1 by rw [hbase, one_pow]
  rw [scatteringWeight_mk]
  have hs : (cycleGraph L hL).stepScattering ((0 : Fin 1), b) ((0 : Fin 1), b) = 1 := by
    rw [(cycleGraph L hL).stepScattering_eq_of_not_turnback (by cases b <;> simp)]
    have hsrc : (cycleGraph L hL).stepSrc ((0 : Fin 1), b) = () := rfl
    rw [hsrc, cycleGraph_vertexDegree]; norm_num
  simp [cycleStepList, hs]

@[simp, grind =] theorem orbitStepCount_cycleOrbitFwd (m : ℕ) (hm : 0 < m) :
    (cycleGraph L hL).orbitStepCount (cycleOrbitFwd L hL m hm) = m :=
  cycleOrbit_stepCount L hL false m hm

@[simp, grind =] theorem orbitStepCount_cycleOrbitBwd (m : ℕ) (hm : 0 < m) :
    (cycleGraph L hL).orbitStepCount (cycleOrbitBwd L hL m hm) = m :=
  cycleOrbit_stepCount L hL true m hm

@[simp, grind =] theorem orbitLength_cycleOrbitFwd (m : ℕ) (hm : 0 < m) :
    (cycleGraph L hL).orbitLength (cycleOrbitFwd L hL m hm) = (m : ℝ) * L :=
  cycleOrbit_length L hL false m hm

@[simp, grind =] theorem orbitLength_cycleOrbitBwd (m : ℕ) (hm : 0 < m) :
    (cycleGraph L hL).orbitLength (cycleOrbitBwd L hL m hm) = (m : ℝ) * L :=
  cycleOrbit_length L hL true m hm

@[simp, grind =] theorem takePrim_cycleOrbitFwd (m : ℕ) (hm : 0 < m) :
    (cycleGraph L hL).takePrim (cycleOrbitFwd L hL m hm) = cycleOrbitFwd L hL 1 Nat.one_pos :=
  cycleOrbit_takePrim L hL false m hm

@[simp, grind =] theorem takePrim_cycleOrbitBwd (m : ℕ) (hm : 0 < m) :
    (cycleGraph L hL).takePrim (cycleOrbitBwd L hL m hm) = cycleOrbitBwd L hL 1 Nat.one_pos :=
  cycleOrbit_takePrim L hL true m hm

@[simp, grind =] theorem primLength_cycleOrbitFwd (m : ℕ) (hm : 0 < m) :
    (cycleGraph L hL).primLength (cycleOrbitFwd L hL m hm) = L := by
  rw [primLength_def, takePrim_cycleOrbitFwd, orbitLength_cycleOrbitFwd]; simp

@[simp, grind =] theorem primLength_cycleOrbitBwd (m : ℕ) (hm : 0 < m) :
    (cycleGraph L hL).primLength (cycleOrbitBwd L hL m hm) = L := by
  rw [primLength_def, takePrim_cycleOrbitBwd, orbitLength_cycleOrbitBwd]; simp

@[simp, grind =] theorem repetitionCount_cycleOrbitFwd (m : ℕ) (hm : 0 < m) :
    (cycleGraph L hL).repetitionCount (cycleOrbitFwd L hL m hm) = m :=
  cycleOrbit_repetitionCount L hL false m hm

@[simp, grind =] theorem repetitionCount_cycleOrbitBwd (m : ℕ) (hm : 0 < m) :
    (cycleGraph L hL).repetitionCount (cycleOrbitBwd L hL m hm) = m :=
  cycleOrbit_repetitionCount L hL true m hm

@[simp, grind =] theorem scatteringWeight_cycleOrbitFwd (m : ℕ) (hm : 0 < m) :
    (cycleGraph L hL).scatteringWeight (cycleOrbitFwd L hL m hm) = 1 :=
  cycleOrbit_scatteringWeight L hL false m hm

@[simp, grind =] theorem scatteringWeight_cycleOrbitBwd (m : ℕ) (hm : 0 < m) :
    (cycleGraph L hL).scatteringWeight (cycleOrbitBwd L hL m hm) = 1 :=
  cycleOrbit_scatteringWeight L hL true m hm

theorem cycleOrbitFwd_inj {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    cycleOrbitFwd L hL m₁ hm₁ = cycleOrbitFwd L hL m₂ hm₂ ↔ m₁ = m₂ :=
  ⟨fun h ↦ by simpa using congrArg (cycleGraph L hL).orbitStepCount h, fun h ↦ by subst h; rfl⟩

theorem cycleOrbitBwd_inj {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    cycleOrbitBwd L hL m₁ hm₁ = cycleOrbitBwd L hL m₂ hm₂ ↔ m₁ = m₂ :=
  ⟨fun h ↦ by simpa using congrArg (cycleGraph L hL).orbitStepCount h, fun h ↦ by subst h; rfl⟩

theorem cycleOrbitFwd_ne_cycleOrbitBwd {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    cycleOrbitFwd L hL m₁ hm₁ ≠ cycleOrbitBwd L hL m₂ hm₂ := by
  intro h; rw [cycleOrbitFwd, cycleOrbitBwd, PeriodicOrbit.mk_eq_mk_iff] at h
  have hmem : ((0 : Fin 1), false) ∈ ((cycleStepList L hL false).iterate m₁ hm₁).steps := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm₁.ne'
    simp [cycleStepList, List.replicate_succ]
  rw [h.mem_iff] at hmem
  simp only [ClosedStepList.iterate_steps, cycleStepList, List.mem_flatten,
    List.mem_replicate] at hmem
  rcases hmem with ⟨_, ⟨_, rfl⟩, heq⟩; simp at heq

/-- Every periodic orbit on `cycleGraph L hL` neither purely forward nor purely backward has
zero standard vertex scattering weight. -/
theorem scatteringWeight_cycleGraph_eq_zero (p : (cycleGraph L hL).PeriodicOrbit)
    (hfwd : ∀ m hm, p ≠ cycleOrbitFwd L hL m hm)
    (hbwd : ∀ m hm, p ≠ cycleOrbitBwd L hL m hm) :
    (cycleGraph L hL).scatteringWeight p = 0 := by
  induction p with | h c =>
  rw [scatteringWeight_mk]; apply List.prod_eq_zero; by_contra h0
  have hnot_turn : ∀ q ∈ c.steps.zip (c.steps.rotate 1), q.1 = q.2 := fun q hq ↦ by
    have hne : (cycleGraph L hL).stepScattering q.1 q.2 ≠ 0 :=
      fun hz ↦ h0 (List.mem_map.mpr ⟨q, hq, hz⟩)
    have hnb : q.1.2 = q.2.2 := by_contra fun hdiff ↦ hne <| by
      rw [(cycleGraph L hL).stepScattering_eq_of_turnback
        ⟨Subsingleton.elim _ _, Bool.eq_not_iff.mpr hdiff⟩]
      have hsrc : (cycleGraph L hL).stepSrc q.2 = () := rfl
      rw [hsrc, cycleGraph_vertexDegree]; norm_num
    exact Prod.ext (Subsingleton.elim _ _) hnb
  have hrot1 : c.steps.rotate 1 = c.steps := by
    refine List.ext_getElem (List.length_rotate c.steps 1) fun i hi₁ hi₂ ↦ ?_
    have hmem : (c.steps[i], (c.steps.rotate 1)[i]) ∈ c.steps.zip (c.steps.rotate 1) := by
      rw [← List.getElem_zip (i := i)]; exact List.getElem_mem (by simp [hi₂])
    exact (hnot_turn _ hmem).symm
  obtain ⟨⟨e, b⟩, ha⟩ := List.rotate_one_eq_self_iff_eq_replicate.mp hrot1
  obtain rfl : e = 0 := Subsingleton.elim _ _
  have hrep : c.steps = (List.replicate c.steps.length [(0, b)]).flatten :=
    ha.trans (replicate_singleton_eq_flatten ((0 : Fin 1), b) c.steps.length)
  have hrot_b :
      c.steps ~r ((cycleStepList L hL b).iterate c.steps.length c.stepCount_pos).steps := by
    erw [ClosedStepList.iterate_steps]
    change c.steps ~r (List.replicate c.steps.length [(0, b)]).flatten
    conv_lhs => rw [hrep]
  cases b
  · exact hfwd c.steps.length c.stepCount_pos (PeriodicOrbit.mk_eq_mk_iff.mpr hrot_b)
  · exact hbwd c.steps.length c.stepCount_pos (PeriodicOrbit.mk_eq_mk_iff.mpr hrot_b)

@[simp, grind =] theorem minOrbitLength_cycleGraph : (cycleGraph L hL).minOrbitLength = L := by
  refine (cycleGraph L hL).minOrbitLength_eq_iInf.trans ((iInf_congr fun e ↦ ?_).trans ciInf_const)
  simp
end CycleOrbits

section Witnesses
private lemma eq_cycleOrbitFwd_mem {L : ℝ} {hL : 0 < L} {c : (cycleGraph L hL).ClosedStepList}
    {m : ℕ} {hm : 0 < m} (h : PeriodicOrbit.mk c = cycleOrbitFwd L hL m hm) :
    ∀ s ∈ c.steps, s.2 = false := by
  rw [cycleOrbitFwd, PeriodicOrbit.mk_eq_mk_iff, ClosedStepList.iterate_steps] at h
  intro s hs; rw [h.mem_iff] at hs; simp [cycleStepList] at hs; simp [hs]

private lemma eq_cycleOrbitBwd_mem {L : ℝ} {hL : 0 < L} {c : (cycleGraph L hL).ClosedStepList}
    {m : ℕ} {hm : 0 < m} (h : PeriodicOrbit.mk c = cycleOrbitBwd L hL m hm) :
    ∀ s ∈ c.steps, s.2 = true := by
  rw [cycleOrbitBwd, PeriodicOrbit.mk_eq_mk_iff, ClosedStepList.iterate_steps] at h
  intro s hs; rw [h.mem_iff] at hs; simp [cycleStepList] at hs; simp [hs]

/-- Nontrivial witness on `cycleGraph`: a `2`-step backtracking orbit has `orbitLength = 2` and
`scatteringWeight = 0`. -/
theorem exists_cycleOrbit_backtrack_witness :
    ∃ p : (cycleGraph 1 zero_lt_one).PeriodicOrbit,
      (cycleGraph 1 zero_lt_one).orbitLength p = 2 ∧
      (cycleGraph 1 zero_lt_one).scatteringWeight p = 0 := by
  let G := cycleGraph 1 zero_lt_one
  refine ⟨PeriodicOrbit.mk (ClosedStepList.backtrack G 0), by simp [G], ?_⟩
  refine scatteringWeight_cycleGraph_eq_zero 1 zero_lt_one _ (fun m hm h ↦ ?_) (fun m hm h ↦ ?_)
  · exact Bool.noConfusion (eq_cycleOrbitFwd_mem h ((0 : Fin 1), true) (by simp))
  · exact Bool.noConfusion (eq_cycleOrbitBwd_mem h ((0 : Fin 1), false) (by simp))

/-- Nontrivial bouquet witness (`2` loops of lengths `1` and `3`) demonstrating negative
scattering weight `-1/8` at degree `4` and `minOrbitLength = 1`. -/
theorem exists_bouquet_negative_scattering_witness :
    let ℓ : Fin 2 → ℝ := ![1, 3]
    let hℓ : ∀ i, 0 < ℓ i := fun i ↦ match i with | 0 => zero_lt_one | 1 => by simp [ℓ]
    let G := bouquetGraph 2 ℓ hℓ
    ∃ p : G.PeriodicOrbit, G.scatteringWeight p = -(1 / 8 : ℝ) ∧ G.minOrbitLength = 1 := by
  let ℓ : Fin 2 → ℝ := ![1, 3]
  let hℓ : ∀ i, 0 < ℓ i := fun i ↦ match i with | 0 => zero_lt_one | 1 => by simp [ℓ]
  let G := bouquetGraph 2 ℓ hℓ
  have hdeg : G.vertexDegree () = 4 := by rw [vertexDegree_eq_card_filter_add]; simp [G]
  let c : G.ClosedStepList :=
    { steps := [(0, false), (0, true), (1, false)], nonempty := List.cons_ne_nil _ _
      isClosed := fun p hp ↦ by
        simp only [List.rotate_cons_succ, List.rotate_zero, List.cons_append, List.nil_append,
          List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> rfl }
  refine ⟨PeriodicOrbit.mk c, ?_, ?_⟩
  · have hs1 : G.stepScattering (0, false) (0, true) = -(1 / 2 : ℝ) := by
      rw [G.stepScattering_eq_of_turnback (s₁ := (0, false)) (s₂ := (0, true)) ⟨rfl, rfl⟩,
        show G.stepSrc (0, true) = () from rfl, hdeg]; norm_num
    have hs2 : G.stepScattering (0, true) (1, false) = 1 / 2 := by
      rw [G.stepScattering_eq_of_not_turnback (s₁ := (0, true)) (s₂ := (1, false)) (by simp),
        show G.stepSrc (1, false) = () from rfl, hdeg]; norm_num
    have hs3 : G.stepScattering (1, false) (0, false) = 1 / 2 := by
      rw [G.stepScattering_eq_of_not_turnback (s₁ := (1, false)) (s₂ := (0, false)) (by simp),
        show G.stepSrc (0, false) = () from rfl, hdeg]; norm_num
    rw [scatteringWeight_mk]
    change (List.map (fun q ↦ G.stepScattering q.1 q.2)
      ([(0, false), (0, true), (1, false)].zip
        ([(0, false), (0, true), (1, false)].rotate 1))).prod = -(1 / 8 : ℝ)
    simp only [List.rotate_cons_succ, List.rotate_zero, List.cons_append, List.nil_append,
      List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]; rw [hs1, hs2, hs3]; norm_num
  · refine G.minOrbitLength_eq_iInf.trans (le_antisymm ?_ (le_ciInf fun i ↦ ?_))
    · exact (ciInf_le ((Set.finite_range _).bddBelow) 0).trans (by simp [G, ℓ])
    · match i with | 0 => simp [G, ℓ] | 1 => simp [G, ℓ]
end Witnesses

end CanonicalOrbits

end MetricGraph
