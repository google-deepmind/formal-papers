module

public import PaperLib.Dynamics.NilfactorGowers.MalcevHaar
public import PaperLib.Dynamics.NilfactorGowers.MalcevPoly
public import PaperLib.Dynamics.NilfactorGowers.TorusEquidistribution

/-!
# Coordinate Lattices, Degree Profiles, Vertical Fourier Modes, and Central Quotients

Coordinate-level induction infrastructure for Green–Tao nilmanifold equidistribution:

* `QuotientGroup.IsCoordLattice`: closure of $\mathbb{Z}^d$ under `malcevMul c` and
  `malcevInv c`, together with `QuotientGroup.IsRightIntPeriodic` and
  `QuotientGroup.IsLeftMalcevLip`.
* `QuotientGroup.degProfile` & `QuotientGroup.wf_degProfileRel`: lexicographic degree
  profile counting coordinates from highest step $s$ down to $1$, well-founded for
  induction across all three Green–Tao reductions.
* Centrality of the last Malcev coordinate (`malcevMul_single_last_left` / `right`) and
  1D Fejér vertical frequency decomposition `QuotientGroup.vertMode`, preserving exact
  $B$-bounds, exact global left-Lipschitz constants, right-$\mathbb{Z}^d$-periodicity,
  and integrals.
* Reduction 1 (`cQuot`, `degQuot`, `FQuot`): central quotient $G / Z$ dropping the last
  coordinate when the vertical frequency vanishes.
-/

@[expose] public section

open AddCircle Filter MeasureTheory Metric Set Topology
open scoped Real ENNReal Topology

namespace QuotientGroup

/-! ### Section 1: Coordinate Lattices, Periodicity, and Global Left-Lipschitz Observables -/

/-- Closure of the integer lattice $\mathbb{Z}^d$ under the coordinate Malcev group law
`malcevMul c` and inverse `malcevInv c`. -/
def IsCoordLattice {d : ℕ} (c : Fin d → Fin d → Fin d → ℝ) : Prop :=
  (∀ x y : Fin d → ℤ, ∀ r : Fin d, ∃ z : ℤ,
    malcevMul c (fun i ↦ (x i : ℝ)) (fun i ↦ (y i : ℝ)) r = (z : ℝ)) ∧
  (∀ x : Fin d → ℤ, ∀ r : Fin d, ∃ z : ℤ,
    malcevInv c (fun i ↦ (x i : ℝ)) r = (z : ℝ))

@[simp] theorem isCoordLattice_iff {d : ℕ} (c : Fin d → Fin d → Fin d → ℝ) :
    IsCoordLattice c ↔
      (∀ x y : Fin d → ℤ, ∀ r : Fin d, ∃ z : ℤ,
        malcevMul c (fun i ↦ (x i : ℝ)) (fun i ↦ (y i : ℝ)) r = (z : ℝ)) ∧
      (∀ x : Fin d → ℤ, ∀ r : Fin d, ∃ z : ℤ,
        malcevInv c (fun i ↦ (x i : ℝ)) r = (z : ℝ)) :=
  Iff.rfl

theorem IsCoordLattice.exists_mul {d : ℕ} {c : Fin d → Fin d → Fin d → ℝ}
    (h : IsCoordLattice c) (x y : Fin d → ℤ) :
    ∃ z : Fin d → ℤ,
      malcevMul c (fun i ↦ (x i : ℝ)) (fun i ↦ (y i : ℝ)) = fun r ↦ (z r : ℝ) :=
  ⟨fun r ↦ Classical.choose (h.1 x y r), funext fun r ↦ Classical.choose_spec (h.1 x y r)⟩

theorem IsCoordLattice.exists_inv {d : ℕ} {c : Fin d → Fin d → Fin d → ℝ}
    (h : IsCoordLattice c) (x : Fin d → ℤ) :
    ∃ z : Fin d → ℤ, malcevInv c (fun i ↦ (x i : ℝ)) = fun r ↦ (z r : ℝ) :=
  ⟨fun r ↦ Classical.choose (h.2 x r), funext fun r ↦ Classical.choose_spec (h.2 x r)⟩

theorem isCoordLattice_of_int_scale {d : ℕ} {c : Fin d → Fin d → Fin d → ℝ}
    (hc : ∀ i j r : Fin d, ∃ m : ℤ, c i j r = (bchIntScale d : ℝ) * (m : ℝ)) :
    IsCoordLattice c :=
  ⟨fun x y r ↦ exists_int_malcevMul hc (fun i ↦ ⟨x i, rfl⟩) (fun i ↦ ⟨y i, rfl⟩) r,
    fun x r ↦ exists_int_malcevInv hc (fun i ↦ ⟨x i, rfl⟩) r⟩

/-- Right-$\mathbb{Z}^d$-periodicity of an observable on coordinate Malcev space. -/
def IsRightIntPeriodic {d : ℕ} (c : Fin d → Fin d → Fin d → ℝ)
    (F : (Fin d → ℝ) → ℂ) : Prop :=
  ∀ (x : Fin d → ℝ) (γ : Fin d → ℤ),
    F (malcevMul c x (fun i ↦ (γ i : ℝ))) = F x

@[simp] theorem isRightIntPeriodic_iff {d : ℕ} (c : Fin d → Fin d → Fin d → ℝ)
    (F : (Fin d → ℝ) → ℂ) :
    IsRightIntPeriodic c F ↔
      ∀ (x : Fin d → ℝ) (γ : Fin d → ℤ),
        F (malcevMul c x (fun i ↦ (γ i : ℝ))) = F x :=
  Iff.rfl

/-- Global left-translation Lipschitz regularity in coordinate Malcev form. -/
def IsLeftMalcevLip {d : ℕ} (c : Fin d → Fin d → Fin d → ℝ) (L : ℝ)
    (F : (Fin d → ℝ) → ℂ) : Prop :=
  ∀ ε x : Fin d → ℝ, ‖F (malcevMul c ε x) - F x‖ ≤ L * ∑ r : Fin d, |ε r|

@[simp] theorem isLeftMalcevLip_iff {d : ℕ} (c : Fin d → Fin d → Fin d → ℝ) (L : ℝ)
    (F : (Fin d → ℝ) → ℂ) :
    IsLeftMalcevLip c L F ↔
      ∀ ε x : Fin d → ℝ, ‖F (malcevMul c ε x) - F x‖ ≤ L * ∑ r : Fin d, |ε r| :=
  Iff.rfl

theorem IsLeftMalcevLip.continuous {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    {L : ℝ} {F : (Fin d → ℝ) → ℂ} (hL : 0 ≤ L) (hF : IsLeftMalcevLip c L F) :
    Continuous F := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro δ hδ
  have hcont_eps : Continuous (fun y : Fin d → ℝ ↦ malcevMul c y (malcevInv c x)) :=
    (continuous_malcevMul c).comp (continuous_id.prodMk continuous_const)
  have hcont_sum : Continuous (fun y : Fin d → ℝ ↦
      L * ∑ r : Fin d, |malcevMul c y (malcevInv c x) r|) :=
    continuous_const.mul (continuous_finsetSum _ fun r _ ↦
      continuous_abs.comp ((continuous_apply r).comp hcont_eps))
  have h0 : L * ∑ r : Fin d, |malcevMul c x (malcevInv c x) r| = 0 := by
    rw [malcevMul_inv_right hc.strict hc.skew]
    simp
  have hlim : Tendsto (fun y : Fin d → ℝ ↦
      L * ∑ r : Fin d, |malcevMul c y (malcevInv c x) r|) (𝓝 x) (𝓝 0) :=
    h0 ▸ hcont_sum.continuousAt
  obtain ⟨η, hη, hball⟩ := Metric.tendsto_nhds_nhds.mp hlim δ hδ
  refine ⟨η, hη, fun y hy ↦ ?_⟩
  have hby : L * ∑ r : Fin d, |malcevMul c y (malcevInv c x) r| < δ := by
    have h1 := hball hy
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (mul_nonneg hL (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))] at h1
    exact h1
  have hy_eq : malcevMul c (malcevMul c y (malcevInv c x)) x = y := by
    rw [hc.malcevMul_assoc_real, malcevMul_inv_left hc.strict hc.skew,
      malcevMul_zero_right hc.strict]
  rw [dist_eq_norm]
  calc ‖F y - F x‖
    _ = ‖F (malcevMul c (malcevMul c y (malcevInv c x)) x) - F x‖ := by rw [hy_eq]
    _ ≤ L * ∑ r : Fin d, |malcevMul c y (malcevInv c x) r| := hF _ x
    _ < δ := hby

/-! ### Section 2: Lexicographic Degree Profile and Well-Founded Induction Order -/

/-- Degree profile of `deg : Fin d → ℕ` relative to step `s`: coordinate `j : Fin s` counts
the number of Malcev coordinates of degree `s - j.1` (highest degree `s` at `j = 0`). -/
def degProfile (s : ℕ) {d : ℕ} (deg : Fin d → ℕ) : Fin s → ℕ :=
  fun j ↦ (Finset.univ.filter fun r : Fin d ↦ deg r = s - j.val).card

@[simp] theorem degProfile_apply (s : ℕ) {d : ℕ} (deg : Fin d → ℕ) (j : Fin s) :
    degProfile s deg j = (Finset.univ.filter fun r : Fin d ↦ deg r = s - j.val).card :=
  rfl

/-- Strict lexicographic order on degree profiles `Fin s → ℕ` (highest degree compared first). -/
def degProfileRel (s : ℕ) (f g : Fin s → ℕ) : Prop :=
  ∃ i : Fin s, (∀ j : Fin s, j < i → f j = g j) ∧ f i < g i

@[simp] theorem degProfileRel_iff (s : ℕ) (f g : Fin s → ℕ) :
    degProfileRel s f g ↔ ∃ i : Fin s, (∀ j : Fin s, j < i → f j = g j) ∧ f i < g i :=
  Iff.rfl

/-- The lexicographic order `degProfileRel s` on `Fin s → ℕ` is well-founded for every `s`. -/
theorem wf_degProfileRel (s : ℕ) : WellFounded (degProfileRel s) := by
  induction s with
  | zero =>
    refine ⟨fun f ↦ ⟨f, fun _ h ↦ ?_⟩⟩
    obtain ⟨i, _⟩ := h
    exact Fin.elim0 i
  | succ s ih =>
    let split : (Fin (s + 1) → ℕ) → ℕ × (Fin s → ℕ) :=
      fun f ↦ (f 0, fun i ↦ f i.succ)
    have hwf_prod : WellFounded (Prod.Lex (· < ·) (degProfileRel s)) :=
      WellFounded.prod_lex (wellFounded_lt (α := ℕ)) ih
    refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) (degProfileRel s)) split) ?_
      (InvImage.wf split hwf_prod)
    intro f g hfg
    obtain ⟨i, hlt, hi⟩ := hfg
    refine Fin.cases ?_ ?_ i hlt hi
    · intro _ h0
      exact Prod.Lex.left _ _ h0
    · intro i' hlt' hi'
      have h0 : f 0 = g 0 := hlt' 0 (Fin.succ_pos i')
      have htail : degProfileRel s (fun j ↦ f j.succ) (fun j ↦ g j.succ) :=
        ⟨i', fun j hj ↦ hlt' j.succ (Fin.succ_lt_succ_iff.mpr hj), hi'⟩
      change Prod.Lex (· < ·) (degProfileRel s) (f 0, fun j ↦ f j.succ) (g 0, fun j ↦ g j.succ)
      rw [h0]
      exact Prod.Lex.right (g 0) htail

/-! ### Section 3: Centrality of the Last Malcev Coordinate -/

theorem bchCoord_single_last_right {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    {r_last : Fin d} (hlast : ∀ i : Fin d, i ≤ r_last)
    (x : Fin d → A) (t : A) :
    bchCoord c x (Pi.single r_last t) = x + Pi.single r_last t := by
  funext r
  by_cases hr : r = r_last
  · subst hr
    have h1 := bchCoord_eq_add_of_y_zero_lt hstrict (x := x) (y := Pi.single r t)
      (r := r) (fun i hi ↦ Pi.single_eq_of_ne (M := fun _ ↦ A) (Fin.ne_of_lt hi) t)
    simpa only [Pi.add_apply] using h1
  · have hlt : r.val < r_last.val := lt_of_le_of_ne (hlast r) (fun h ↦ hr (Fin.ext h))
    have h1 := bchCoord_eq_left_of_y_zero_lt hstrict (x := x) (y := Pi.single r_last t)
      (m := r_last.val) (fun i hi ↦ Pi.single_eq_of_ne (M := fun _ ↦ A) (Fin.ne_of_lt hi) t) hlt
    simp only [h1, Pi.add_apply, Pi.single_eq_of_ne hr, add_zero]

theorem bchCoord_single_last_left {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    (hskew : ∀ i j r : Fin d, c i j r = -c j i r)
    (hassoc : ∀ x y z : Fin d → A,
      bchCoord c (bchCoord c x y) z = bchCoord c x (bchCoord c y z))
    {r_last : Fin d} (hlast : ∀ i : Fin d, i ≤ r_last)
    (t : A) (y : Fin d → A) :
    bchCoord c (Pi.single r_last t) y = Pi.single r_last t + y := by
  have hneg : bchCoord c (-y) (Pi.single r_last (-t)) = -(Pi.single r_last t + y) := by
    rw [bchCoord_single_last_right hstrict hlast (-y) (-t)]
    funext r
    by_cases hr : r = r_last
    · subst hr; simp [add_comm]
    · simp [Pi.single_eq_of_ne hr]
  have hprod : bchCoord c (bchCoord c (Pi.single r_last t) y)
      (-(Pi.single r_last t + y)) = 0 := by
    rw [← hneg, ← hassoc, hassoc (Pi.single r_last t) y (-y),
      bchCoord_neg_right hstrict hskew, bchCoord_zero_right hstrict,
      bchCoord_single_last_right hstrict hlast]
    funext r
    by_cases hr : r = r_last
    · subst hr; simp
    · simp [Pi.single_eq_of_ne hr]
  calc bchCoord c (Pi.single r_last t) y
    _ = bchCoord c (bchCoord c (Pi.single r_last t) y) 0 :=
        (bchCoord_zero_right hstrict _).symm
    _ = bchCoord c (bchCoord c (Pi.single r_last t) y)
          (bchCoord c (-(Pi.single r_last t + y)) (Pi.single r_last t + y)) := by
        rw [bchCoord_neg_left hstrict hskew]
    _ = bchCoord c (bchCoord c (bchCoord c (Pi.single r_last t) y)
          (-(Pi.single r_last t + y))) (Pi.single r_last t + y) :=
        (hassoc _ _ _).symm
    _ = bchCoord c 0 (Pi.single r_last t + y) := by rw [hprod]
    _ = Pi.single r_last t + y := bchCoord_zero_left hstrict hskew _

theorem malcevToExp_update_last {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    {r_last : Fin d} (hlast : ∀ i : Fin d, i ≤ r_last)
    (x : Fin d → A) (t : A) :
    malcevToExp c (Function.update x r_last (x r_last + t)) =
      malcevToExp c x + Pi.single r_last t := by
  have hd_eq : r_last.val + 1 = d := by
    have hlt : r_last.val < d := r_last.isLt
    have hge : d - 1 ≤ r_last.val := by
      have h0 : 0 < d := lt_of_le_of_lt (Nat.zero_le _) hlt
      exact hlast ⟨d - 1, Nat.sub_lt h0 Nat.one_pos⟩
    omega
  have hlast_eq : (⟨r_last.val, r_last.isLt⟩ : Fin d) = r_last := Fin.ext rfl
  have hexp (u : Fin d → A) :
      malcevToExp c u = malcevToExpAux c u r_last.val + Pi.single r_last (u r_last) := by
    have hd_step : malcevToExpAux c u d = malcevToExpAux c u (r_last.val + 1) :=
      congrArg (malcevToExpAux c u) hd_eq.symm
    rw [malcevToExp_def, hd_step, malcevToExpAux_succ]
    simp only [r_last.isLt, ↓reduceDIte, hlast_eq]
    exact bchCoord_single_last_right hstrict hlast _ _
  have haux : malcevToExpAux c (Function.update x r_last (x r_last + t)) r_last.val =
      malcevToExpAux c x r_last.val := by
    refine malcevToExpAux_congr_lt c (m := r_last.val) fun i hi ↦ ?_
    exact Function.update_of_ne (Fin.ne_of_lt hi) _ x
  rw [hexp, hexp, haux, Function.update_self]
  funext r
  by_cases hr : r = r_last
  · subst hr; simp [add_assoc]
  · simp [Pi.single_eq_of_ne hr]

theorem malcevMul_single_last_right {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    (hskew : ∀ i j r : Fin d, c i j r = -c j i r)
    {r_last : Fin d} (hlast : ∀ i : Fin d, i ≤ r_last)
    (x : Fin d → A) (t : A) :
    malcevMul c x (Pi.single r_last t) = Function.update x r_last (x r_last + t) := by
  rw [malcevMul_def, malcevToExp_single hstrict hskew,
    bchCoord_single_last_right hstrict hlast,
    ← malcevToExp_update_last hstrict hlast, expToMalcev_malcevToExp hstrict]

theorem malcevMul_single_last_left {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    (hskew : ∀ i j r : Fin d, c i j r = -c j i r)
    (hassoc : ∀ x y z : Fin d → A,
      bchCoord c (bchCoord c x y) z = bchCoord c x (bchCoord c y z))
    {r_last : Fin d} (hlast : ∀ i : Fin d, i ≤ r_last)
    (t : A) (x : Fin d → A) :
    malcevMul c (Pi.single r_last t) x = Function.update x r_last (x r_last + t) := by
  rw [malcevMul_def, malcevToExp_single hstrict hskew,
    bchCoord_single_last_left hstrict hskew hassoc hlast,
    add_comm, ← malcevToExp_update_last hstrict hlast, expToMalcev_malcevToExp hstrict]

theorem malcevInv_single_last {d : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    (hskew : ∀ i j r : Fin d, c i j r = -c j i r)
    (r_last : Fin d) (t : A) :
    malcevInv c (Pi.single r_last t) = Pi.single r_last (-t) := by
  rw [malcevInv_def, malcevToExp_single hstrict hskew, ← Pi.single_neg,
    expToMalcev_single hstrict hskew]

/-! ### Section 4: 1D Fejér Vertical Frequency Decomposition Along `r_last` -/

/-- Vertical Fourier mode of frequency $k \in \mathbb{Z}$ along the central last coordinate
`r_last`: $F_k(x) = \int_0^1 F(x + u e_{d-1}) e(-k u)\,du$. -/
noncomputable def vertMode {d : ℕ} (r_last : Fin d) (F : (Fin d → ℝ) → ℂ)
    (k : ℤ) (x : Fin d → ℝ) : ℂ :=
  ∫ u in Set.Ioc (0 : ℝ) 1,
    F (Function.update x r_last (x r_last + u)) *
      charExp (((-(k : ℝ) * u : ℝ) : AddCircle (1 : ℝ)))

lemma vertMode_def {d : ℕ} (r_last : Fin d) (F : (Fin d → ℝ) → ℂ)
    (k : ℤ) (x : Fin d → ℝ) :
    vertMode r_last F k x =
      ∫ u in Set.Ioc (0 : ℝ) 1,
        F (Function.update x r_last (x r_last + u)) *
          charExp (((-(k : ℝ) * u : ℝ) : AddCircle (1 : ℝ))) :=
  rfl

private lemma charExp_int_eq_one (m : ℤ) :
    charExp (((m : ℝ) : AddCircle (1 : ℝ))) = 1 := by
  have hz : (((m : ℝ) : AddCircle (1 : ℝ))) = 0 := by
    rw [← QuotientAddGroup.mk_zero, QuotientAddGroup.eq_iff_sub_mem]
    exact ⟨m, by simp [zsmul_eq_mul]⟩
  rw [hz, charExp_zero]

private lemma integral_Ioc_shift_one_periodic {h : ℝ → ℂ} (hcont : Continuous h)
    (hper : ∀ u : ℝ, ∀ m : ℤ, h (u + (m : ℝ)) = h u) (s : ℝ) :
    ∫ u in Set.Ioc (0 : ℝ) 1, h (u + s) = ∫ u in Set.Ioc (0 : ℝ) 1, h u := by
  let g : (Fin 1 → ℝ) → ℂ := fun v ↦ h (v 0)
  have hg_cont : Continuous g := hcont.comp (continuous_apply 0)
  have hg_per : ∀ v (m : Fin 1 → ℤ), g (fun r ↦ v r + (m r : ℝ)) = g v :=
    fun v m ↦ hper (v 0) (m 0)
  have hshift := integral_unitCubeMeasure_shift_periodic
    (hg_cont.aestronglyMeasurable) hg_per (fun _ : Fin 1 ↦ s)
  have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ)
      (unitCubeMeasure 1) ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)) := by
    rw [unitCubeMeasure_def]
    exact measurePreserving_funUnique ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)) (Fin 1)
  have h1 : ∫ v, g (fun r ↦ v r + s) ∂unitCubeMeasure 1 =
      ∫ u in Set.Ioc (0 : ℝ) 1, h (u + s) := by
    have := hmp.integral_comp' (g := fun u : ℝ ↦ h (u + s))
    simpa [g, MeasurableEquiv.funUnique] using this
  have h2 : ∫ v, g v ∂unitCubeMeasure 1 = ∫ u in Set.Ioc (0 : ℝ) 1, h u := by
    have := hmp.integral_comp' (g := h)
    simpa [g, MeasurableEquiv.funUnique] using this
  rw [← h1, ← h2, hshift]

private lemma apply_update_last_add_int {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    {r_last : Fin d} (hlast : ∀ i : Fin d, i ≤ r_last)
    {F : (Fin d → ℝ) → ℂ} (hF_per : IsRightIntPeriodic c F)
    (x : Fin d → ℝ) (u : ℝ) (m : ℤ) :
    F (Function.update x r_last (u + (m : ℝ))) = F (Function.update x r_last u) := by
  let γ : Fin d → ℤ := Pi.single r_last m
  have heq : Function.update x r_last (u + (m : ℝ)) =
      malcevMul c (Function.update x r_last u) (fun i ↦ (γ i : ℝ)) := by
    have hsing : (fun i : Fin d ↦ (γ i : ℝ)) = Pi.single r_last (m : ℝ) := by
      funext i
      by_cases hi : i = r_last
      · subst hi; simp [γ]
      · simp [γ, Pi.single_eq_of_ne hi]
    rw [hsing, malcevMul_single_last_right hc.strict hc.skew hlast,
      Function.update_self, Function.update_idem]
  rw [heq]
  exact hF_per _ γ

private lemma continuous_update_last {d : ℕ} (r_last : Fin d)
    {F : (Fin d → ℝ) → ℂ} (hF_cont : Continuous F) (x : Fin d → ℝ) :
    Continuous (fun u : ℝ ↦ F (Function.update x r_last u)) :=
  hF_cont.comp (continuous_pi fun r ↦ by
    by_cases hr : r = r_last
    · subst hr; simp only [Function.update_self]; exact continuous_id
    · simp only [Function.update_of_ne hr]; exact continuous_const)

theorem vertMode_update_last_add {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    {r_last : Fin d} (hlast : ∀ i : Fin d, i ≤ r_last)
    {F : (Fin d → ℝ) → ℂ} (hF_cont : Continuous F) (hF_per : IsRightIntPeriodic c F)
    (k : ℤ) (x : Fin d → ℝ) (t : ℝ) :
    vertMode r_last F k (Function.update x r_last (x r_last + t)) =
      charExp ((((k : ℝ) * t : ℝ) : AddCircle (1 : ℝ))) * vertMode r_last F k x := by
  rw [vertMode_def, vertMode_def, ← integral_const_mul]
  let h : ℝ → ℂ := fun u ↦
    F (Function.update x r_last (x r_last + u)) *
      charExp (((-(k : ℝ) * u : ℝ) : AddCircle (1 : ℝ)))
  have hh_cont : Continuous h :=
    ((continuous_update_last r_last hF_cont x).comp (continuous_const.add continuous_id)).mul
      (continuous_charExp.comp (continuous_quotient_mk'.comp
        (continuous_const.mul continuous_id)))
  have hh_per : ∀ u : ℝ, ∀ m : ℤ, h (u + (m : ℝ)) = h u := by
    intro u m
    dsimp only [h]
    have hF_shift : F (Function.update x r_last (x r_last + (u + (m : ℝ)))) =
        F (Function.update x r_last (x r_last + u)) := by
      rw [← add_assoc]
      exact apply_update_last_add_int hc hlast hF_per x (x r_last + u) m
    have hch : charExp (((-(k : ℝ) * (u + (m : ℝ)) : ℝ) : AddCircle (1 : ℝ))) =
        charExp (((-(k : ℝ) * u : ℝ) : AddCircle (1 : ℝ))) := by
      rw [show -(k : ℝ) * (u + (m : ℝ)) = -(k : ℝ) * u + (((-(k * m) : ℤ) : ℝ)) by
            push_cast; ring,
        QuotientAddGroup.mk_add, charExp_add, charExp_int_eq_one, mul_one]
    rw [hF_shift, hch]
  have hshift := integral_Ioc_shift_one_periodic hh_cont hh_per t
  calc ∫ u in Set.Ioc (0 : ℝ) 1,
        F (Function.update (Function.update x r_last (x r_last + t)) r_last
          (Function.update x r_last (x r_last + t) r_last + u)) *
          charExp (((-(k : ℝ) * u : ℝ) : AddCircle (1 : ℝ)))
    _ = ∫ u in Set.Ioc (0 : ℝ) 1,
          charExp ((((k : ℝ) * t : ℝ) : AddCircle (1 : ℝ))) * h (u + t) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
        dsimp only [h]
        rw [Function.update_self, Function.update_idem, add_assoc, add_comm t u, ← add_assoc,
          mul_left_comm, ← charExp_add, ← QuotientAddGroup.mk_add]
        congr 2; congr 1; ring
    _ = charExp ((((k : ℝ) * t : ℝ) : AddCircle (1 : ℝ))) *
          ∫ u in Set.Ioc (0 : ℝ) 1, h (u + t) := integral_const_mul _ _
    _ = charExp ((((k : ℝ) * t : ℝ) : AddCircle (1 : ℝ))) *
          ∫ u in Set.Ioc (0 : ℝ) 1, h u := by rw [hshift]
    _ = ∫ u in Set.Ioc (0 : ℝ) 1,
          charExp ((((k : ℝ) * t : ℝ) : AddCircle (1 : ℝ))) * h u := (integral_const_mul _ _).symm

theorem vertMode_rightIntPeriodic {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    {r_last : Fin d} (hlast : ∀ i : Fin d, i ≤ r_last)
    {F : (Fin d → ℝ) → ℂ} (hF_per : IsRightIntPeriodic c F) (k : ℤ) :
    IsRightIntPeriodic c (vertMode r_last F k) := by
  intro x γ
  rw [vertMode_def, vertMode_def]
  refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
  have heq : Function.update (malcevMul c x (fun i ↦ (γ i : ℝ))) r_last
      (malcevMul c x (fun i ↦ (γ i : ℝ)) r_last + u) =
      malcevMul c (Function.update x r_last (x r_last + u)) (fun i ↦ (γ i : ℝ)) := by
    rw [← malcevMul_single_last_left hc.strict hc.skew hc.bchCoord_assoc_real hlast,
      ← hc.malcevMul_assoc_real,
      malcevMul_single_last_left hc.strict hc.skew hc.bchCoord_assoc_real hlast]
  rw [heq, hF_per]

theorem norm_vertMode_le {d : ℕ} (r_last : Fin d) {F : (Fin d → ℝ) → ℂ} {B : ℝ}
    (hF_bdd : ∀ x, ‖F x‖ ≤ B) (k : ℤ) (x : Fin d → ℝ) :
    ‖vertMode r_last F k x‖ ≤ B := by
  rw [vertMode_def]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ u in Set.Ioc (0 : ℝ) 1,
        ‖F (Function.update x r_last (x r_last + u)) *
          charExp (((-(k : ℝ) * u : ℝ) : AddCircle (1 : ℝ)))‖
    _ ≤ ∫ _ in Set.Ioc (0 : ℝ) 1, B := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          continuous_const.integrableOn_Ioc (ae_of_all _ fun u ↦ ?_)
        dsimp only
        rw [norm_mul, norm_charExp, mul_one]
        exact hF_bdd _
    _ = B := by simp

theorem vertMode_leftMalcevLip {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    {r_last : Fin d} (hlast : ∀ i : Fin d, i ≤ r_last)
    {F : (Fin d → ℝ) → ℂ} {L : ℝ} (hF_cont : Continuous F)
    (hF_lip : IsLeftMalcevLip c L F) (k : ℤ) :
    IsLeftMalcevLip c L (vertMode r_last F k) := by
  intro ε x
  rw [vertMode_def, vertMode_def]
  have hint (z : Fin d → ℝ) :
      IntegrableOn (fun u : ℝ ↦
        F (Function.update z r_last (z r_last + u)) *
          charExp (((-(k : ℝ) * u : ℝ) : AddCircle (1 : ℝ))))
        (Set.Ioc (0 : ℝ) 1) volume :=
    (((continuous_update_last r_last hF_cont z).comp (continuous_const.add continuous_id)).mul
      (continuous_charExp.comp (continuous_quotient_mk'.comp
        (continuous_const.mul continuous_id)))).integrableOn_Ioc
  rw [← integral_sub (hint (malcevMul c ε x)) (hint x)]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ u in Set.Ioc (0 : ℝ) 1,
        ‖F (Function.update (malcevMul c ε x) r_last (malcevMul c ε x r_last + u)) *
            charExp (((-(k : ℝ) * u : ℝ) : AddCircle (1 : ℝ))) -
          F (Function.update x r_last (x r_last + u)) *
            charExp (((-(k : ℝ) * u : ℝ) : AddCircle (1 : ℝ)))‖
    _ ≤ ∫ _ in Set.Ioc (0 : ℝ) 1, L * ∑ r : Fin d, |ε r| := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          continuous_const.integrableOn_Ioc (ae_of_all _ fun u ↦ ?_)
        dsimp only
        rw [← sub_mul, norm_mul, norm_charExp, mul_one]
        have heq : Function.update (malcevMul c ε x) r_last (malcevMul c ε x r_last + u) =
            malcevMul c ε (Function.update x r_last (x r_last + u)) := by
          rw [← malcevMul_single_last_right hc.strict hc.skew hlast, hc.malcevMul_assoc_real,
            malcevMul_single_last_right hc.strict hc.skew hlast]
        rw [heq]
        exact hF_lip ε _
    _ = L * ∑ r : Fin d, |ε r| := by simp

theorem continuous_vertMode {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    {r_last : Fin d} (hlast : ∀ i : Fin d, i ≤ r_last)
    {F : (Fin d → ℝ) → ℂ} {L : ℝ} (hL : 0 ≤ L) (hF_cont : Continuous F)
    (hF_lip : IsLeftMalcevLip c L F) (k : ℤ) :
    Continuous (vertMode r_last F k) :=
  (vertMode_leftMalcevLip hc hlast hF_cont hF_lip k).continuous hc hL

theorem sum_fejerWeight_vertMode_eq_fejerConv1D {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    {r_last : Fin d} (hlast : ∀ i : Fin d, i ≤ r_last)
    {F : (Fin d → ℝ) → ℂ} (hF_cont : Continuous F) (hF_per : IsRightIntPeriodic c F)
    {K : ℕ} (hK : 1 ≤ K) (x : Fin d → ℝ) :
    ∑ k ∈ Finset.Ioo (-(K : ℤ)) (K : ℤ), (fejerWeight K k : ℂ) * vertMode r_last F k x =
      fejerConv1D K (fun u ↦ F (Function.update x r_last u)) (x r_last) := by
  let g : ℝ → ℂ := fun u ↦ F (Function.update x r_last u)
  have hg_cont : Continuous g := continuous_update_last r_last hF_cont x
  have hg_per : ∀ u : ℝ, ∀ m : ℤ, g (u + (m : ℝ)) = g u :=
    fun u m ↦ apply_update_last_add_int hc hlast hF_per x u m
  rw [fejerConv1D_fourier hK hg_cont hg_per (x r_last)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_assoc]
  congr 1
  rw [vertMode_def, mul_comm _ (charExp _), ← integral_const_mul]
  let h : ℝ → ℂ := fun u ↦ g u * charExp (((-(k : ℝ) * u : ℝ) : AddCircle (1 : ℝ)))
  have hh_cont : Continuous h :=
    hg_cont.mul (continuous_charExp.comp (continuous_quotient_mk'.comp
      (continuous_const.mul continuous_id)))
  have hh_per : ∀ u : ℝ, ∀ m : ℤ, h (u + (m : ℝ)) = h u := by
    intro u m
    dsimp only [h]
    rw [hg_per u m,
      show -(k : ℝ) * (u + (m : ℝ)) = -(k : ℝ) * u + (((-(k * m) : ℤ) : ℝ)) by
        push_cast; ring,
      QuotientAddGroup.mk_add, charExp_add, charExp_int_eq_one, mul_one]
  have hshift := integral_Ioc_shift_one_periodic hh_cont hh_per (x r_last)
  calc ∫ u in Set.Ioc (0 : ℝ) 1,
        g (x r_last + u) * charExp (((-(k : ℝ) * u : ℝ) : AddCircle (1 : ℝ)))
    _ = ∫ u in Set.Ioc (0 : ℝ) 1,
          charExp ((((k : ℝ) * x r_last : ℝ) : AddCircle (1 : ℝ))) * h (u + x r_last) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
        dsimp only [h]
        rw [add_comm u (x r_last), mul_left_comm, ← charExp_add, ← QuotientAddGroup.mk_add]
        congr 2; congr 1; ring
    _ = charExp ((((k : ℝ) * x r_last : ℝ) : AddCircle (1 : ℝ))) *
          ∫ u in Set.Ioc (0 : ℝ) 1, h (u + x r_last) := integral_const_mul _ _
    _ = charExp ((((k : ℝ) * x r_last : ℝ) : AddCircle (1 : ℝ))) *
          ∫ u in Set.Ioc (0 : ℝ) 1, h u := by rw [hshift]
    _ = ∫ u in Set.Ioc (0 : ℝ) 1,
          charExp ((((k : ℝ) * x r_last : ℝ) : AddCircle (1 : ℝ))) *
            (g u * charExp ((((-(k : ℤ) : ℝ) * u : ℝ) : AddCircle (1 : ℝ)))) := by
        rw [← integral_const_mul]

theorem norm_sum_fejerWeight_vertMode_sub_le {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    {r_last : Fin d} (hlast : ∀ i : Fin d, i ≤ r_last)
    {F : (Fin d → ℝ) → ℂ} {B L η : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) (hη : 0 < η)
    (hF_cont : Continuous F) (hF_bdd : ∀ x, ‖F x‖ ≤ B)
    (hF_per : IsRightIntPeriodic c F) (hF_lip : IsLeftMalcevLip c L F)
    {K : ℕ} (hK : 1 ≤ K) (x : Fin d → ℝ) :
    ‖(∑ k ∈ Finset.Ioo (-(K : ℤ)) (K : ℤ),
        (fejerWeight K k : ℂ) * vertMode r_last F k x) - F x‖ ≤
      L * η + B / (2 * (K : ℝ) * η ^ 2) := by
  rw [sum_fejerWeight_vertMode_eq_fejerConv1D hc hlast hF_cont hF_per hK x]
  let g : ℝ → ℂ := fun u ↦ F (Function.update x r_last u)
  have hg_cont : Continuous g := continuous_update_last r_last hF_cont x
  have hg_lip : ∀ u v : ℝ, ‖g u - g v‖ ≤ L * ‖((u - v : ℝ) : AddCircle (1 : ℝ))‖ := by
    intro u v
    let m : ℤ := round (u - v)
    have hnorm : |u - v - (m : ℝ)| = ‖((u - v : ℝ) : AddCircle (1 : ℝ))‖ := by
      have h1 : (((u - v : ℝ) : AddCircle (1 : ℝ))) =
          (((u - v - (m : ℝ) : ℝ) : AddCircle (1 : ℝ))) := by
        rw [QuotientAddGroup.eq_iff_sub_mem]
        exact ⟨m, by simp [zsmul_eq_mul]⟩
      rw [h1]
      exact ((AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr (by
        have hle := abs_sub_round (u - v)
        simpa [m] using hle)).symm
    have hshift : g (v + (m : ℝ)) = g v :=
      apply_update_last_add_int hc hlast hF_per x v m
    have hmul : Function.update x r_last u =
        malcevMul c (Pi.single r_last (u - v - (m : ℝ)))
          (Function.update x r_last (v + (m : ℝ))) := by
      rw [malcevMul_single_last_left hc.strict hc.skew hc.bchCoord_assoc_real hlast,
        Function.update_self, Function.update_idem]
      congr 1; ring
    calc ‖g u - g v‖
      _ = ‖F (malcevMul c (Pi.single r_last (u - v - (m : ℝ)))
            (Function.update x r_last (v + (m : ℝ)))) -
            F (Function.update x r_last (v + (m : ℝ)))‖ := by
          rw [← hshift]; dsimp only [g]; rw [← hmul]
      _ ≤ L * ∑ r : Fin d, |Pi.single r_last (u - v - (m : ℝ)) r| := hF_lip _ _
      _ = L * |u - v - (m : ℝ)| := by
          congr 1
          rw [Finset.sum_eq_single r_last]
          · simp
          · intro r _ hr; simp [Pi.single_eq_of_ne hr]
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = L * ‖((u - v : ℝ) : AddCircle (1 : ℝ))‖ := by rw [hnorm]
  have hgx : g (x r_last) = F x := by simp [g]
  simpa only [hgx] using
    norm_fejerConv1D_sub_le hK hB hL hη hg_cont (fun u ↦ hF_bdd _) hg_lip (x r_last)

theorem integral_vertMode_eq_zero {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    {r_last : Fin d} (hlast : ∀ i : Fin d, i ≤ r_last)
    {F : (Fin d → ℝ) → ℂ} {L : ℝ} (hL : 0 ≤ L)
    (hF_cont : Continuous F) (hF_per : IsRightIntPeriodic c F)
    (hF_lip : IsLeftMalcevLip c L F) {k : ℤ} (hk : k ≠ 0) :
    ∫ x, vertMode r_last F k x ∂unitCubeMeasure d = 0 := by
  let t : ℝ := 1 / (2 * (k : ℝ))
  have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hch : charExp ((((k : ℝ) * t : ℝ) : AddCircle (1 : ℝ))) = -1 := by
    have hkt : (k : ℝ) * t = 1 / 2 := by dsimp only [t]; field_simp [hkR]
    rw [hkt, charExp_mk]
    have hexp : (2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ)) =
        (Real.pi : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp, Complex.exp_pi_mul_I]
  have hcont_v : Continuous (vertMode r_last F k) :=
    continuous_vertMode hc hlast hL hF_cont hF_lip k
  have hper_v : IsRightIntPeriodic c (vertMode r_last F k) :=
    vertMode_rightIntPeriodic hc hlast hF_per k
  have hshift := integral_unitCubeMeasure_malcevMul_left hc.strict hper_v
    hcont_v.aestronglyMeasurable (Pi.single r_last t)
  have hI : ∫ x, vertMode r_last F k x ∂unitCubeMeasure d =
      -(∫ x, vertMode r_last F k x ∂unitCubeMeasure d) := by
    calc ∫ x, vertMode r_last F k x ∂unitCubeMeasure d
      _ = ∫ x, vertMode r_last F k (malcevMul c (Pi.single r_last t) x)
            ∂unitCubeMeasure d := hshift.symm
      _ = ∫ x, (-1 : ℂ) * vertMode r_last F k x ∂unitCubeMeasure d := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only
          rw [malcevMul_single_last_left hc.strict hc.skew hc.bchCoord_assoc_real hlast,
            vertMode_update_last_add hc hlast hF_cont hF_per k x t, hch]
      _ = -(∫ x, vertMode r_last F k x ∂unitCubeMeasure d) := by
          rw [integral_const_mul]; ring
  have h2 : (2 : ℂ) * ∫ x, vertMode r_last F k x ∂unitCubeMeasure d = 0 := by
    linear_combination hI
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

theorem integral_vertMode_zero {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    {r_last : Fin d} (hlast : ∀ i : Fin d, i ≤ r_last)
    {F : (Fin d → ℝ) → ℂ} {B : ℝ}
    (hF_cont : Continuous F) (hF_bdd : ∀ x, ‖F x‖ ≤ B)
    (hF_per : IsRightIntPeriodic c F) :
    ∫ x, vertMode r_last F 0 x ∂unitCubeMeasure d =
      ∫ x, F x ∂unitCubeMeasure d := by
  let μ₁ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)
  have hprob₁ : IsProbabilityMeasure μ₁ := ⟨by simp [μ₁, Real.volume_Ioc]⟩
  let Ψ : (Fin d → ℝ) → ℝ → ℂ := fun x u ↦ F (malcevMul c (Pi.single r_last u) x)
  have hcont_sing : Continuous (fun p : (Fin d → ℝ) × ℝ ↦ (Pi.single r_last p.2 : Fin d → ℝ)) :=
    continuous_pi fun r ↦ by
      by_cases hr : r = r_last
      · subst hr
        exact (continuous_snd (X := Fin d → ℝ) (Y := ℝ)).congr fun p ↦
          (Pi.single_eq_same (M := fun _ ↦ ℝ) r p.2).symm
      · exact (continuous_const (X := (Fin d → ℝ) × ℝ) (y := (0 : ℝ))).congr fun p ↦
          (Pi.single_eq_of_ne (M := fun _ ↦ ℝ) hr p.2).symm
  have hΨ_cont : Continuous (Function.uncurry Ψ) :=
    hF_cont.comp ((continuous_malcevMul c).comp (hcont_sing.prodMk continuous_fst))
  have hΨ_int : Integrable (Function.uncurry Ψ) ((unitCubeMeasure d).prod μ₁) :=
    Integrable.of_bound hΨ_cont.aestronglyMeasurable B (ae_of_all _ fun p ↦ hF_bdd _)
  have hvert : ∀ x, vertMode r_last F 0 x = ∫ u, Ψ x u ∂μ₁ := by
    intro x
    rw [vertMode_def]
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
    simp only [Ψ, Int.cast_zero, neg_zero, zero_mul, QuotientAddGroup.mk_zero,
      charExp_zero, mul_one,
      malcevMul_single_last_left hc.strict hc.skew hc.bchCoord_assoc_real hlast]
  simp_rw [hvert]
  rw [integral_integral_swap hΨ_int]
  have hinner (u : ℝ) : ∫ x, Ψ x u ∂unitCubeMeasure d = ∫ x, F x ∂unitCubeMeasure d :=
    integral_unitCubeMeasure_malcevMul_left hc.strict hF_per hF_cont.aestronglyMeasurable
      (Pi.single r_last u)
  simp_rw [hinner]
  simp [μ₁]

/-! ### Section 5: Reduction 1 — Central Quotient $G / Z$ -/

/-- Projected structure constants on the central quotient $\mathbb{R}^{d_1}$ obtained by
dropping the last coordinate `Fin.last d₁`. -/
def cQuot {d₁ : ℕ} (c : Fin (d₁ + 1) → Fin (d₁ + 1) → Fin (d₁ + 1) → ℝ) :
    Fin d₁ → Fin d₁ → Fin d₁ → ℝ :=
  fun i j r ↦ c i.castSucc j.castSucc r.castSucc

@[simp] theorem cQuot_apply {d₁ : ℕ} (c : Fin (d₁ + 1) → Fin (d₁ + 1) → Fin (d₁ + 1) → ℝ)
    (i j r : Fin d₁) :
    cQuot c i j r = c i.castSucc j.castSucc r.castSucc :=
  rfl

/-- Projected degree assignment on the central quotient $\mathbb{R}^{d_1}$. -/
def degQuot {d₁ : ℕ} (deg : Fin (d₁ + 1) → ℕ) : Fin d₁ → ℕ :=
  fun i ↦ deg i.castSucc

@[simp] theorem degQuot_apply {d₁ : ℕ} (deg : Fin (d₁ + 1) → ℕ) (i : Fin d₁) :
    degQuot deg i = deg i.castSucc :=
  rfl

/-- Descended observable on the central quotient $\mathbb{R}^{d_1}$ for a `Fin.last`-invariant
observable on $\mathbb{R}^{d_1 + 1}$. -/
def FQuot {d₁ : ℕ} (F : (Fin (d₁ + 1) → ℝ) → ℂ) (y : Fin d₁ → ℝ) : ℂ :=
  F (Fin.snoc y 0)

@[simp] theorem FQuot_apply {d₁ : ℕ} (F : (Fin (d₁ + 1) → ℝ) → ℂ) (y : Fin d₁ → ℝ) :
    FQuot F y = F (Fin.snoc y 0) :=
  rfl

theorem cQuot_strict {d₁ : ℕ} {c : Fin (d₁ + 1) → Fin (d₁ + 1) → Fin (d₁ + 1) → ℝ}
    (hstrict : ∀ i j r : Fin (d₁ + 1), r ≤ max i j → c i j r = 0) :
    ∀ i j r : Fin d₁, r ≤ max i j → cQuot c i j r = 0 := by
  intro i j r hr
  refine hstrict i.castSucc j.castSucc r.castSucc ?_
  rcases le_max_iff.mp hr with h | h
  · exact le_max_of_le_left (Fin.castSucc_le_castSucc_iff.mpr h)
  · exact le_max_of_le_right (Fin.castSucc_le_castSucc_iff.mpr h)

theorem bchCoord_quot {d₁ : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin (d₁ + 1) → Fin (d₁ + 1) → Fin (d₁ + 1) → ℝ}
    (hstrict : ∀ i j r : Fin (d₁ + 1), r ≤ max i j → c i j r = 0)
    (x y : Fin (d₁ + 1) → A) (r : Fin d₁) :
    bchCoord c x y r.castSucc =
      bchCoord (cQuot c) (fun i ↦ x i.castSucc) (fun i ↦ y i.castSucc) r := by
  let M : Fin d₁ → Fin (d₁ + 1) → ℝ := fun a i ↦ if i = a.castSucc then 1 else 0
  have hM : ∀ i j : Fin (d₁ + 1), ∀ a : Fin d₁,
      ∑ r₁ : Fin (d₁ + 1), M a r₁ * c i j r₁ =
        ∑ p : Fin d₁, ∑ q : Fin d₁, cQuot c p q a * M p i * M q j := by
    intro i j a
    have hL : ∑ r₁ : Fin (d₁ + 1), M a r₁ * c i j r₁ = c i j a.castSucc := by
      rw [Finset.sum_eq_single a.castSucc]
      · simp [M]
      · intro r₁ _ hr₁; simp [M, hr₁]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hL]
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · have h0 : c (Fin.last d₁) j a.castSucc = 0 :=
        hstrict _ _ _ (le_max_of_le_left (Fin.le_last _))
      rw [h0]
      symm
      refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
      have hne : Fin.last d₁ ≠ p.castSucc := (Fin.castSucc_lt_last p).ne'
      simp [M, hne]
    · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · have h0 : c i'.castSucc (Fin.last d₁) a.castSucc = 0 :=
          hstrict _ _ _ (le_max_of_le_right (Fin.le_last _))
        rw [h0]
        symm
        refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
        have hne : Fin.last d₁ ≠ q.castSucc := (Fin.castSucc_lt_last q).ne'
        simp [M, hne]
      · symm
        rw [Finset.sum_eq_single i']
        · rw [Finset.sum_eq_single j']
          · simp [M, cQuot_apply]
          · intro q _ hq
            have hne : j'.castSucc ≠ q.castSucc := fun h ↦ hq (Fin.castSucc_inj.mp h).symm
            simp [M, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro p _ hp
          refine Finset.sum_eq_zero fun q _ ↦ ?_
          have hne : i'.castSucc ≠ p.castSucc := fun h ↦ hp (Fin.castSucc_inj.mp h).symm
          simp [M, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
  have hlin := bchCoord_linear_map hstrict (cQuot_strict hstrict) M hM x y r
  have hMx (z : Fin (d₁ + 1) → A) (a : Fin d₁) :
      ∑ i : Fin (d₁ + 1), algebraMap ℝ A (M a i) * z i = z a.castSucc := by
    rw [Finset.sum_eq_single a.castSucc]
    · simp [M]
    · intro i _ hi; simp [M, hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  simpa only [hMx] using hlin

theorem malcevToExp_quot {d₁ : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin (d₁ + 1) → Fin (d₁ + 1) → Fin (d₁ + 1) → ℝ}
    (hstrict : ∀ i j r : Fin (d₁ + 1), r ≤ max i j → c i j r = 0)
    (x : Fin (d₁ + 1) → A) (r : Fin d₁) :
    malcevToExp c x r.castSucc =
      malcevToExp (cQuot c) (fun i ↦ x i.castSucc) r := by
  have haux : ∀ m ≤ d₁, ∀ r : Fin d₁,
      malcevToExpAux c x m r.castSucc =
        malcevToExpAux (cQuot c) (fun i ↦ x i.castSucc) m r := by
    intro m
    induction m with
    | zero => intro _ _; rfl
    | succ m ih =>
      intro hm r
      have hm1 : m < d₁ := hm
      have hm2 : m < d₁ + 1 := by omega
      rw [malcevToExpAux_succ, malcevToExpAux_succ]
      simp only [hm1, hm2, ↓reduceDIte]
      rw [bchCoord_quot hstrict]
      congr 1
      · funext i; exact ih (Nat.le_of_lt hm1) i
      · funext i
        by_cases hi : i = ⟨m, hm1⟩
        · subst hi
          have heq : (⟨m, hm1⟩ : Fin d₁).castSucc = ⟨m, hm2⟩ := Fin.ext rfl
          rw [heq, Pi.single_eq_same, Pi.single_eq_same]
        · have hne : i.castSucc ≠ (⟨m, hm2⟩ : Fin (d₁ + 1)) := by
            intro h; exact hi (Fin.ext (congrArg (fun x : Fin (d₁ + 1) ↦ x.val) h))
          rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hi]
  rw [malcevToExp_def, malcevToExp_def, malcevToExpAux_succ]
  simp only [Nat.lt_succ_self d₁, ↓reduceDIte]
  have hlast : (⟨d₁, Nat.lt_succ_self d₁⟩ : Fin (d₁ + 1)) = Fin.last d₁ := Fin.ext rfl
  rw [hlast, bchCoord_single_last_right hstrict Fin.le_last, Pi.add_apply,
    Pi.single_eq_of_ne (Fin.castSucc_lt_last r).ne, add_zero]
  exact haux d₁ le_rfl r

theorem expToMalcev_quot {d₁ : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin (d₁ + 1) → Fin (d₁ + 1) → Fin (d₁ + 1) → ℝ}
    (hstrict : ∀ i j r : Fin (d₁ + 1), r ≤ max i j → c i j r = 0)
    (u : Fin (d₁ + 1) → A) (r : Fin d₁) :
    expToMalcev c u r.castSucc =
      expToMalcev (cQuot c) (fun i ↦ u i.castSucc) r := by
  have h := congrFun (expToMalcev_malcevToExp (cQuot_strict hstrict)
    (fun i ↦ expToMalcev c u i.castSucc)) r
  rw [← h]
  congr 1
  funext i
  rw [← malcevToExp_quot hstrict, malcevToExp_expToMalcev hstrict]

theorem malcevMul_quot {d₁ : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin (d₁ + 1) → Fin (d₁ + 1) → Fin (d₁ + 1) → ℝ}
    (hstrict : ∀ i j r : Fin (d₁ + 1), r ≤ max i j → c i j r = 0)
    (x y : Fin (d₁ + 1) → A) (r : Fin d₁) :
    malcevMul c x y r.castSucc =
      malcevMul (cQuot c) (fun i ↦ x i.castSucc) (fun i ↦ y i.castSucc) r := by
  rw [malcevMul_def, malcevMul_def, expToMalcev_quot hstrict]
  congr 1
  funext i
  rw [bchCoord_quot hstrict]
  congr 1 <;> funext j <;> exact malcevToExp_quot hstrict _ j

theorem malcevInv_quot {d₁ : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    {c : Fin (d₁ + 1) → Fin (d₁ + 1) → Fin (d₁ + 1) → ℝ}
    (hstrict : ∀ i j r : Fin (d₁ + 1), r ≤ max i j → c i j r = 0)
    (x : Fin (d₁ + 1) → A) (r : Fin d₁) :
    malcevInv c x r.castSucc =
      malcevInv (cQuot c) (fun i ↦ x i.castSucc) r := by
  rw [malcevInv_def, malcevInv_def, expToMalcev_quot hstrict]
  congr 1
  funext i
  simp only [Pi.neg_apply, malcevToExp_quot hstrict]

theorem IsCoordMalcev.quot {s d₁ : ℕ} {Q : ℝ} {deg : Fin (d₁ + 1) → ℕ}
    {c : Fin (d₁ + 1) → Fin (d₁ + 1) → Fin (d₁ + 1) → ℝ}
    (hc : IsCoordMalcev s (d₁ + 1) Q deg c) (hd₁ : 1 ≤ d₁) :
    IsCoordMalcev s d₁ Q (degQuot deg) (cQuot c) := by
  refine ⟨hc.1, hd₁, hc.2.2.1, ?_, fun r ↦ hc.2.2.2.2.1 r.castSucc, ?_,
    cQuot_strict hc.strict, fun i j r ↦ hc.skew i.castSucc j.castSucc r.castSucc,
    fun i j r hne ↦ hc.graded i.castSucc j.castSucc r.castSucc hne,
    fun i j r ↦ hc.2.2.2.2.2.2.2.2.2.1 i.castSucc j.castSucc r.castSucc, ?_⟩
  · have hle : (d₁ : ℝ) ≤ ((d₁ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ d₁
    exact hle.trans hc.2.2.2.1
  · intro i j hij
    exact hc.2.2.2.2.2.1 (Fin.castSucc_le_castSucc_iff.mpr hij)
  · intro x y z
    funext r
    have hsnoc (u : Fin d₁ → ℝ) :
        (fun i : Fin d₁ ↦ Fin.snoc (α := fun _ ↦ ℝ) u 0 i.castSucc) = u :=
      funext fun i ↦ by simp [Fin.snoc_castSucc]
    have h1 := congrFun (hc.bchCoord_assoc_real (Fin.snoc (α := fun _ ↦ ℝ) x 0)
      (Fin.snoc (α := fun _ ↦ ℝ) y 0) (Fin.snoc (α := fun _ ↦ ℝ) z 0)) r.castSucc
    rw [bchCoord_quot hc.strict, bchCoord_quot hc.strict] at h1
    have hL : (fun i : Fin d₁ ↦
        bchCoord c (Fin.snoc (α := fun _ ↦ ℝ) x 0) (Fin.snoc (α := fun _ ↦ ℝ) y 0) i.castSucc) =
        bchCoord (cQuot c) x y :=
      funext fun i ↦ by rw [bchCoord_quot hc.strict, hsnoc, hsnoc]
    have hR : (fun i : Fin d₁ ↦
        bchCoord c (Fin.snoc (α := fun _ ↦ ℝ) y 0) (Fin.snoc (α := fun _ ↦ ℝ) z 0) i.castSucc) =
        bchCoord (cQuot c) y z :=
      funext fun i ↦ by rw [bchCoord_quot hc.strict, hsnoc, hsnoc]
    simpa only [hsnoc, hL, hR] using h1

theorem IsCoordLattice.quot {d₁ : ℕ} {c : Fin (d₁ + 1) → Fin (d₁ + 1) → Fin (d₁ + 1) → ℝ}
    (hstrict : ∀ i j r : Fin (d₁ + 1), r ≤ max i j → c i j r = 0)
    (hlat : IsCoordLattice c) :
    IsCoordLattice (cQuot c) := by
  refine ⟨fun x y r ↦ ?_, fun x r ↦ ?_⟩
  · obtain ⟨z, hz⟩ := hlat.1 (Fin.snoc (α := fun _ ↦ ℤ) x 0)
      (Fin.snoc (α := fun _ ↦ ℤ) y 0) r.castSucc
    refine ⟨z, ?_⟩
    rw [← hz, malcevMul_quot hstrict]
    congr 1 <;> funext i <;> simp [Fin.snoc_castSucc]
  · obtain ⟨z, hz⟩ := hlat.2 (Fin.snoc (α := fun _ ↦ ℤ) x 0) r.castSucc
    refine ⟨z, ?_⟩
    rw [← hz, malcevInv_quot hstrict]
    congr 1
    funext i; simp [Fin.snoc_castSucc]

theorem degProfile_quot_lt {s d₁ : ℕ} {deg : Fin (d₁ + 1) → ℕ}
    (hdeg : ∀ r, 1 ≤ deg r ∧ deg r ≤ s) (hmono : Monotone deg) :
    degProfileRel s (degProfile s (degQuot deg)) (degProfile s deg) := by
  have hs_last := hdeg (Fin.last d₁)
  let j₀ : Fin s := ⟨s - deg (Fin.last d₁), by omega⟩
  refine ⟨j₀, fun j hj ↦ ?_, ?_⟩
  · have hgt : deg (Fin.last d₁) < s - j.val := by
      have : j.val < s - deg (Fin.last d₁) := hj
      omega
    have h0 : ∀ r : Fin (d₁ + 1), deg r ≠ s - j.val := fun r ↦ by
      have hle : deg r ≤ deg (Fin.last d₁) := hmono (Fin.le_last r)
      omega
    have h1 : degProfile s (degQuot deg) j = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun r _ ↦ h0 r.castSucc)
    have h2 : degProfile s deg j = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun r _ ↦ h0 r)
    rw [h1, h2]
  · have hval : s - j₀.val = deg (Fin.last d₁) := by dsimp only [j₀]; omega
    simp only [degProfile_apply, degQuot_apply, hval]
    let f : Fin d₁ → Fin (d₁ + 1) := Fin.castSucc
    have hsub : (Finset.univ.filter fun r : Fin d₁ ↦ deg r.castSucc = deg (Fin.last d₁)).image f ⊂
        Finset.univ.filter fun r : Fin (d₁ + 1) ↦ deg r = deg (Fin.last d₁) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨Fin.last d₁, by simp, ?_⟩
        intro hmem
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
        exact (Fin.castSucc_lt_last i).ne hi
      · intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    have hcard := Finset.card_lt_card hsub
    rwa [Finset.card_image_of_injective _ (Fin.castSucc_injective d₁)] at hcard

theorem IsCoordPolySeq.quot {d₁ : ℕ} {deg : Fin (d₁ + 1) → ℕ}
    {c : Fin (d₁ + 1) → Fin (d₁ + 1) → Fin (d₁ + 1) → ℝ}
    {g : ℤ → Fin (d₁ + 1) → ℝ} (hg : IsCoordPolySeq deg c g) :
    IsCoordPolySeq (degQuot deg) (cQuot c) (fun n i ↦ g n i.castSucc) := by
  obtain ⟨P, hP_deg, hP_eval⟩ := hg
  exact ⟨fun i ↦ P i.castSucc, fun i ↦ hP_deg i.castSucc,
    fun n ↦ funext fun i ↦ congrFun (hP_eval n) i.castSucc⟩

theorem FQuot_eq_of_last_inv {d₁ : ℕ} {F : (Fin (d₁ + 1) → ℝ) → ℂ}
    (hinv : ∀ (x : Fin (d₁ + 1) → ℝ) (t : ℝ),
      F (Function.update x (Fin.last d₁) (x (Fin.last d₁) + t)) = F x)
    (x : Fin (d₁ + 1) → ℝ) :
    FQuot F (fun i ↦ x i.castSucc) = F x := by
  rw [FQuot_apply]
  have heq : Fin.snoc (fun i : Fin d₁ ↦ x i.castSucc) 0 =
      Function.update x (Fin.last d₁) (x (Fin.last d₁) + (-x (Fin.last d₁))) := by
    funext r
    refine Fin.lastCases ?_ (fun i ↦ ?_) r
    · simp
    · simp
  rw [heq, hinv]

theorem FQuot_rightIntPeriodic {d₁ : ℕ} {c : Fin (d₁ + 1) → Fin (d₁ + 1) → Fin (d₁ + 1) → ℝ}
    (hstrict : ∀ i j r : Fin (d₁ + 1), r ≤ max i j → c i j r = 0)
    {F : (Fin (d₁ + 1) → ℝ) → ℂ}
    (hinv : ∀ (x : Fin (d₁ + 1) → ℝ) (t : ℝ),
      F (Function.update x (Fin.last d₁) (x (Fin.last d₁) + t)) = F x)
    (hF_per : IsRightIntPeriodic c F) :
    IsRightIntPeriodic (cQuot c) (FQuot F) := by
  intro y γ
  let γ' : Fin (d₁ + 1) → ℤ := Fin.snoc (α := fun _ ↦ ℤ) γ 0
  have h1 : malcevMul (cQuot c) y (fun i ↦ (γ i : ℝ)) =
      fun i ↦ malcevMul c (Fin.snoc (α := fun _ ↦ ℝ) y 0) (fun r ↦ (γ' r : ℝ)) i.castSucc := by
    funext i
    rw [malcevMul_quot hstrict]
    congr 1 <;> funext j <;> simp [γ', Fin.snoc_castSucc]
  rw [h1, FQuot_eq_of_last_inv hinv, hF_per _ γ', FQuot_apply]

theorem norm_FQuot_le {d₁ : ℕ} {F : (Fin (d₁ + 1) → ℝ) → ℂ} {B : ℝ}
    (hF_bdd : ∀ x, ‖F x‖ ≤ B) (y : Fin d₁ → ℝ) :
    ‖FQuot F y‖ ≤ B :=
  hF_bdd (Fin.snoc y 0)

theorem FQuot_leftMalcevLip {d₁ : ℕ} {c : Fin (d₁ + 1) → Fin (d₁ + 1) → Fin (d₁ + 1) → ℝ}
    (hstrict : ∀ i j r : Fin (d₁ + 1), r ≤ max i j → c i j r = 0)
    {F : (Fin (d₁ + 1) → ℝ) → ℂ} {L : ℝ}
    (hinv : ∀ (x : Fin (d₁ + 1) → ℝ) (t : ℝ),
      F (Function.update x (Fin.last d₁) (x (Fin.last d₁) + t)) = F x)
    (hF_lip : IsLeftMalcevLip c L F) :
    IsLeftMalcevLip (cQuot c) L (FQuot F) := by
  intro ε y
  have h1 : malcevMul (cQuot c) ε y =
      fun i ↦ malcevMul c (Fin.snoc (α := fun _ ↦ ℝ) ε 0)
        (Fin.snoc (α := fun _ ↦ ℝ) y 0) i.castSucc := by
    funext i
    rw [malcevMul_quot hstrict]
    congr 1 <;> funext j <;> simp [Fin.snoc_castSucc]
  rw [h1, FQuot_eq_of_last_inv hinv, FQuot_apply]
  refine (hF_lip (Fin.snoc (α := fun _ ↦ ℝ) ε 0) (Fin.snoc (α := fun _ ↦ ℝ) y 0)).trans_eq ?_
  congr 1
  rw [Fin.sum_univ_castSucc]
  simp

theorem continuous_FQuot {d₁ : ℕ} {F : (Fin (d₁ + 1) → ℝ) → ℂ} (hF_cont : Continuous F) :
    Continuous (FQuot F) :=
  hF_cont.comp (continuous_pi fun r ↦
    Fin.lastCases (by simp only [Fin.snoc_last]; exact continuous_const)
      (fun i ↦ by simp only [Fin.snoc_castSucc]; exact continuous_apply i) r)

theorem integral_FQuot {d₁ : ℕ} {F : (Fin (d₁ + 1) → ℝ) → ℂ} {B : ℝ}
    (hF_cont : Continuous F) (hF_bdd : ∀ x, ‖F x‖ ≤ B)
    (hinv : ∀ (x : Fin (d₁ + 1) → ℝ) (t : ℝ),
      F (Function.update x (Fin.last d₁) (x (Fin.last d₁) + t)) = F x) :
    ∫ y, FQuot F y ∂unitCubeMeasure d₁ = ∫ x, F x ∂unitCubeMeasure (d₁ + 1) := by
  let μ₁ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)
  have hprob₁ : IsProbabilityMeasure μ₁ := ⟨by simp [μ₁, Real.volume_Ioc]⟩
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d₁ + 1) ↦ ℝ) (Fin.last d₁)
  have he : MeasurePreserving e (unitCubeMeasure (d₁ + 1)) (μ₁.prod (unitCubeMeasure d₁)) := by
    rw [unitCubeMeasure_def, unitCubeMeasure_def]
    exact measurePreserving_piFinSuccAbove (fun _ : Fin (d₁ + 1) ↦ μ₁) (Fin.last d₁)
  have hcomp : ∫ x, F x ∂unitCubeMeasure (d₁ + 1) =
      ∫ p, F (e.symm p) ∂(μ₁.prod (unitCubeMeasure d₁)) := by
    have h := he.symm.integral_comp' (g := F)
    simpa using h.symm
  have hpeq (p : ℝ × (Fin d₁ → ℝ)) : F (e.symm p) = FQuot F p.2 := by
    rw [← FQuot_eq_of_last_inv hinv (e.symm p)]
    congr 1
    funext i
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  rw [hcomp]
  simp_rw [hpeq]
  have hint : Integrable (fun p : ℝ × (Fin d₁ → ℝ) ↦ FQuot F p.2)
      (μ₁.prod (unitCubeMeasure d₁)) :=
    Integrable.of_bound ((continuous_FQuot hF_cont).comp continuous_snd).aestronglyMeasurable B
      (ae_of_all _ fun p ↦ norm_FQuot_le hF_bdd p.2)
  rw [integral_prod _ hint]
  simp [μ₁]

theorem isCoordHorizChar_snoc_zero {d₁ : ℕ}
    {c : Fin (d₁ + 1) → Fin (d₁ + 1) → Fin (d₁ + 1) → ℝ}
    (hstrict : ∀ i j r : Fin (d₁ + 1), r ≤ max i j → c i j r = 0)
    {k : Fin d₁ → ℤ} (hk : IsCoordHorizChar (cQuot c) k) :
    IsCoordHorizChar c (Fin.snoc (α := fun _ ↦ ℤ) k 0) := by
  intro i j
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Int.cast_zero, zero_mul, add_zero]
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i
  · exact Finset.sum_eq_zero fun r _ ↦ by
      rw [hstrict _ _ _ (le_max_of_le_left (Fin.le_last _)), mul_zero]
  · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · exact Finset.sum_eq_zero fun r _ ↦ by
        rw [hstrict _ _ _ (le_max_of_le_right (Fin.le_last _)), mul_zero]
    · exact hk i' j'

theorem snoc_zero_ne_zero {d₁ : ℕ} {k : Fin d₁ → ℤ} (hk : k ≠ 0) :
    Fin.snoc (α := fun _ ↦ ℤ) k 0 ≠ 0 := by
  intro h
  apply hk
  funext i
  have hi := congrFun h i.castSucc
  simpa only [Fin.snoc_castSucc, Pi.zero_apply] using hi

theorem sum_snoc_zero_mul {d₁ : ℕ} (k : Fin d₁ → ℤ) (x : Fin (d₁ + 1) → ℝ) :
    ∑ r : Fin (d₁ + 1), ((Fin.snoc (α := fun _ ↦ ℤ) k 0 r : ℤ) : ℝ) * x r =
      ∑ i : Fin d₁, (k i : ℝ) * x i.castSucc := by
  rw [Fin.sum_univ_castSucc]
  simp

theorem abs_snoc_zero_le {d₁ : ℕ} {k : Fin d₁ → ℤ} {M : ℝ} (hM : 0 ≤ M)
    (hk : ∀ i : Fin d₁, |(k i : ℝ)| ≤ M) (r : Fin (d₁ + 1)) :
    |((Fin.snoc (α := fun _ ↦ ℤ) k 0 r : ℤ) : ℝ)| ≤ M := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) r
  · simpa using hM
  · simpa using hk i

end QuotientGroup
