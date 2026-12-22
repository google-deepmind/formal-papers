module

public import PaperLib.AlgebraicTopology.PersistentHomology.ElderRule
public import PaperLib.AlgebraicTopology.PersistentHomology.PlanarBottleneck.Basic
public import PaperLib.AlgebraicTopology.PersistentHomology.PlanarBottleneck.Metric
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Off-Diagonal Multisets, the Quotient Metric Space of Persistence Diagrams, and Hausdorff Distance

This module develops off-diagonal multisets of finite planar persistence diagrams, proves that
diagonal-padded planar $\ell_1$ bottleneck distance vanishes if and only if off-diagonal multisets
coincide, constructs the quotient metric space $\mathcal{D}_1$
(`AlgebraicTopology.PlanarDiagramSpace`)
of finite planar persistence diagrams, establishes reindexing, diagonal-padding, $2$-Lipschitz, and
direct-sum elder-pairing identities in $\mathcal{D}_1$, and proves the minimax Hausdorff distance
formulas on nonempty bounded subsets and continuous images of nonempty compact spaces.

## Main declarations

- `AlgebraicTopology.offDiagMultiset`,
  `AlgebraicTopology.planarBottleneckDist_eq_zero_iff_offDiagMultiset_eq`: off-diagonal multiset of
  a finite planar diagram and exact zero-bottleneck characterization.
- `AlgebraicTopology.RawPlanarDiagram`, `AlgebraicTopology.instSetoidRawPlanarDiagram`,
  `AlgebraicTopology.PlanarDiagramSpace`, `AlgebraicTopology.PlanarDiagramSpace.ofFamily`,
  `AlgebraicTopology.PlanarDiagramSpace.offDiagMultiset`: the quotient metric space $\mathcal{D}_1$
  of finite planar persistence diagrams, its injective off-diagonal multiset invariant, and
  direct-sum elder-pairing decompositions.
- `Metric.hausdorffDist_eq_max_sSup_infDist`,
  `Metric.hausdorffDist_range_eq_max_sSup_sInf`,
  `AlgebraicTopology.PlanarDiagramSpace.hausdorffDist_eq_max_sSup_infDist`,
  `AlgebraicTopology.PlanarDiagramSpace.hausdorffDist_range_eq_max_sSup_sInf`: minimax Hausdorff
  distance formulas on nonempty bounded subsets and continuous images of nonempty compact spaces.

## References

* Ryan A. Robinett, Lorenzo Orecchia, Samantha J. Riesenfeld, *Manifold learning and
  optimization using tangent space proxies*, arXiv:2501.12678 (2025) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

namespace AlgebraicTopology

/-! ### Off-diagonal multisets and the quotient metric space $\mathcal{D}_1$ -/

section DiagramSpace

variable {ι ι₁ ι₂ κ : Type*}

/-- Off-diagonal multiset $\mathrm{OffDiag}(D)$ of a finite planar diagram
$D : \iota \to \mathbb{R} \times \mathbb{R}$, retaining all points $D(i)$ with $D(i)_1 \neq D(i)_2$
counted with multiplicity. -/
noncomputable def offDiagMultiset [Fintype ι] (D : ι → ℝ × ℝ) : Multiset (ℝ × ℝ) := by
  classical
  exact (Finset.univ.val.map D).filter fun p ↦ p.1 ≠ p.2

/-- Definitional unfolding of `offDiagMultiset`. -/
lemma offDiagMultiset_def [Fintype ι] [DecidablePred fun p : ℝ × ℝ ↦ p.1 ≠ p.2]
    (D : ι → ℝ × ℝ) :
    offDiagMultiset D = (Finset.univ.val.map D).filter fun p ↦ p.1 ≠ p.2 :=
  congrArg (fun inst : DecidablePred (fun p : ℝ × ℝ ↦ p.1 ≠ p.2) ↦
    @Multiset.filter (ℝ × ℝ) (fun p ↦ p.1 ≠ p.2) inst (Finset.univ.val.map D))
    (Subsingleton.elim _ _)

/-- On an empty finite index type, `offDiagMultiset` is the empty multiset `0`. -/
@[simp, grind =]
lemma offDiagMultiset_of_isEmpty [Fintype ι] [IsEmpty ι] (D : ι → ℝ × ℝ) :
    offDiagMultiset D = 0 := by
  classical
  simp [offDiagMultiset_def]

private lemma count_offDiagMultiset_eq [Fintype ι] [DecidableEq (ℝ × ℝ)]
    [DecidablePred fun q : ℝ × ℝ ↦ q.1 ≠ q.2] (D : ι → ℝ × ℝ) (p : ℝ × ℝ) :
    Multiset.count p (offDiagMultiset D) =
      if p.1 ≠ p.2 then Nat.card {i : ι // D i = p} else 0 := by
  rw [offDiagMultiset_def, Multiset.count_filter]
  split_ifs with hp
  · rw [Multiset.count_map,
      Nat.subtype_card (Finset.univ.filter fun i : ι ↦ D i = p) (fun i ↦ by simp)]
    exact congrArg Multiset.card (Multiset.filter_congr fun i _ ↦ eq_comm)
  · rfl

private lemma offDiagMultiset_eq_iff_card_subtype [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    offDiagMultiset D₁ = offDiagMultiset D₂ ↔
      ∀ p : ℝ × ℝ, p.1 ≠ p.2 →
        Nat.card {i : ι₁ // D₁ i = p} = Nat.card {j : ι₂ // D₂ j = p} := by
  classical
  rw [Multiset.ext]
  constructor
  · intro h p hp
    simpa [count_offDiagMultiset_eq, hp] using h p
  · intro h p
    rw [count_offDiagMultiset_eq, count_offDiagMultiset_eq]
    by_cases hp : p.1 ≠ p.2
    · rw [ite_eq_left hp, ite_eq_left hp]
      exact h p hp
    · rw [ite_eq_right hp, ite_eq_right hp]

/-- Zero-distance characterization: $d_B(D_1, D_2) = 0$ if and only if $D_1$ and $D_2$ have the
same off-diagonal multiset $\mathrm{OffDiag}(D_1) = \mathrm{OffDiag}(D_2)$. -/
theorem planarBottleneckDist_eq_zero_iff_offDiagMultiset_eq [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    planarBottleneckDist D₁ D₂ = 0 ↔ offDiagMultiset D₁ = offDiagMultiset D₂ := by
  rw [offDiagMultiset_eq_iff_card_subtype]
  constructor
  · intro h0 p hp
    obtain ⟨m, hm⟩ := exists_pequiv_planarMatchingCost_eq D₁ D₂
    rw [h0] at hm
    have hp_pos : 0 < planarDiagL1Dist p :=
      abs_pos.mpr (sub_ne_zero.mpr hp.symm)
    have hfwd : ∀ x : {i : ι₁ // D₁ i = p}, ∃ j : ι₂, m x.val = some j ∧ D₂ j = p := by
      rintro ⟨i, hi⟩
      have hL := planarMatchingLeftCost_le_planarMatchingCost D₁ D₂ m i
      rw [hm] at hL
      rcases hmi : m i with _ | j
      · rw [planarMatchingLeftCost_of_eq_none _ _ _ hmi, hi] at hL
        linarith
      · rw [planarMatchingLeftCost_of_eq_some _ _ _ hmi] at hL
        have hdist0 : planarL1Dist (D₁ i) (D₂ j) = 0 :=
          le_antisymm hL (planarL1Dist_nonneg _ _)
        exact ⟨j, rfl, (planarL1Dist_eq_zero_iff.mp hdist0).symm.trans hi⟩
    have hbwd : ∀ y : {j : ι₂ // D₂ j = p}, ∃ i : ι₁, m.symm y.val = some i ∧ D₁ i = p := by
      rintro ⟨j, hj⟩
      have hR := planarMatchingRightCost_le_planarMatchingCost D₁ D₂ m j
      rw [hm] at hR
      rcases hmj : m.symm j with _ | i
      · rw [planarMatchingRightCost_of_symm_eq_none _ _ _ hmj, hj] at hR
        linarith
      · rw [planarMatchingRightCost_of_symm_eq_some _ _ _ hmj] at hR
        have hdist0 : planarL1Dist (D₁ i) (D₂ j) = 0 :=
          le_antisymm hR (planarL1Dist_nonneg _ _)
        exact ⟨i, rfl, (planarL1Dist_eq_zero_iff.mp hdist0).trans hj⟩
    choose f hf using hfwd
    choose g hg using hbwd
    refine Nat.card_congr
      { toFun := fun x ↦ ⟨f x, (hf x).2⟩
        invFun := fun y ↦ ⟨g y, (hg y).2⟩
        left_inv := fun x ↦ by
          apply Subtype.ext
          have hsymm : m.symm (f x) = some x.val := (m.eq_some_iff).mpr (hf x).1
          exact Option.some.inj ((hg ⟨f x, (hf x).2⟩).1.symm.trans hsymm)
        right_inv := fun y ↦ by
          apply Subtype.ext
          have hsome : m (g y) = some y.val := (m.eq_some_iff).mp (hg y).1
          exact Option.some.inj ((hf ⟨g y, (hg y).2⟩).1.symm.trans hsome) }
  · intro hcard
    classical
    have hfcard : ∀ p : ℝ × ℝ, p.1 ≠ p.2 →
        Fintype.card {i : ι₁ // D₁ i = p} = Fintype.card {j : ι₂ // D₂ j = p} := fun p hp ↦ by
      simpa using hcard p hp
    let e (p : ℝ × ℝ) (hp : p.1 ≠ p.2) : {i : ι₁ // D₁ i = p} ≃ {j : ι₂ // D₂ j = p} :=
      Fintype.equivOfCardEq (hfcard p hp)
    let fwd (p : ℝ × ℝ) (i : ι₁) : Option ι₂ :=
      if hp : p.1 ≠ p.2 then if hi : D₁ i = p then some (e p hp ⟨i, hi⟩).val else none else none
    let bwd (p : ℝ × ℝ) (j : ι₂) : Option ι₁ :=
      if hp : p.1 ≠ p.2 then if hj : D₂ j = p then some ((e p hp).symm ⟨j, hj⟩).val else none
      else none
    let m : ι₁ ≃. ι₂ :=
      { toFun := fun i ↦ fwd (D₁ i) i
        invFun := fun j ↦ bwd (D₂ j) j
        inv := fun i j ↦ by
          constructor
          · intro hb
            dsimp only [bwd] at hb
            split_ifs at hb with hj
            simp only [Option.some.injEq] at hb
            have hi : D₁ i = D₂ j := hb ▸ ((e (D₂ j) hj).symm ⟨j, rfl⟩).property
            change fwd (D₁ i) i = some j
            rw [hi]
            dsimp only [fwd]
            rw [dite_eq_left hj, dite_eq_left hi]
            have hsub : (⟨i, hi⟩ : {i' : ι₁ // D₁ i' = D₂ j}) = (e (D₂ j) hj).symm ⟨j, rfl⟩ :=
              Subtype.ext hb.symm
            rw [hsub, Equiv.apply_symm_apply]
          · intro hf
            dsimp only [fwd] at hf
            split_ifs at hf with hi
            simp only [Option.some.injEq] at hf
            have hj : D₂ j = D₁ i := hf ▸ (e (D₁ i) hi ⟨i, rfl⟩).property
            change bwd (D₂ j) j = some i
            rw [hj]
            dsimp only [bwd]
            rw [dite_eq_left hi, dite_eq_left hj]
            have hsub : (⟨j, hj⟩ : {j' : ι₂ // D₂ j' = D₁ i}) = e (D₁ i) hi ⟨i, rfl⟩ :=
              Subtype.ext hf.symm
            rw [hsub, Equiv.symm_apply_apply] }
    refine le_antisymm ((planarBottleneckDist_le_planarMatchingCost D₁ D₂ m).trans ?_)
      (planarBottleneckDist_nonneg D₁ D₂)
    refine planarMatchingCost_le_of_bounds le_rfl (fun i j hij ↦ ?_) (fun i hi ↦ ?_)
      (fun j hj ↦ ?_)
    · change fwd (D₁ i) i = some j at hij
      dsimp only [fwd] at hij
      split_ifs at hij with hne
      simp only [Option.some.injEq] at hij
      have hji : D₂ j = D₁ i := hij ▸ (e (D₁ i) hne ⟨i, rfl⟩).property
      rw [hji, planarL1Dist_self]
    · change fwd (D₁ i) i = none at hi
      dsimp only [fwd] at hi
      by_cases hne : (D₁ i).1 ≠ (D₁ i).2
      · simp [hne] at hi
      · push Not at hne
        exact (planarDiagL1Dist_of_mem_diagonal hne).le
    · change bwd (D₂ j) j = none at hj
      dsimp only [bwd] at hj
      by_cases hne : (D₂ j).1 ≠ (D₂ j).2
      · simp [hne] at hj
      · push Not at hne
        exact (planarDiagL1Dist_of_mem_diagonal hne).le

/-- Raw finite planar diagram carrier $\bigsqcup_{n \in \mathbb{N}} (\mathrm{Fin}\,n \to
\mathbb{R} \times \mathbb{R})$. -/
def RawPlanarDiagram : Type := Σ n : ℕ, Fin n → ℝ × ℝ

/-- Definitional unfolding of `RawPlanarDiagram`. -/
lemma rawPlanarDiagram_def : RawPlanarDiagram = (Σ n : ℕ, Fin n → ℝ × ℝ) := rfl

/-- Bottleneck zero-distance equivalence relation on `RawPlanarDiagram`. -/
noncomputable instance instSetoidRawPlanarDiagram : Setoid RawPlanarDiagram where
  r x y := planarBottleneckDist x.2 y.2 = 0
  iseqv :=
    { refl := fun x ↦ planarBottleneckDist_self x.2
      symm := fun {x y} h ↦ planarBottleneckDist_comm x.2 y.2 ▸ h
      trans := fun {x y z} hxy hyz ↦
        le_antisymm ((planarBottleneckDist_triangle x.2 y.2 z.2).trans (by linarith))
          (planarBottleneckDist_nonneg x.2 z.2) }

/-- Characterization of setoid equivalence on `RawPlanarDiagram` as zero bottleneck distance. -/
@[simp, grind =]
lemma rawPlanarDiagram_equiv_iff (x y : RawPlanarDiagram) :
    x ≈ y ↔ planarBottleneckDist x.2 y.2 = 0 := Iff.rfl

private lemma planarBottleneckDist_congr_of_eq_zero {α₁ α₂ β₁ β₂ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    {A₁ : α₁ → ℝ × ℝ} {B₁ : β₁ → ℝ × ℝ} {A₂ : α₂ → ℝ × ℝ} {B₂ : β₂ → ℝ × ℝ}
    (h₁ : planarBottleneckDist A₁ B₁ = 0) (h₂ : planarBottleneckDist A₂ B₂ = 0) :
    planarBottleneckDist A₁ A₂ = planarBottleneckDist B₁ B₂ := by
  apply le_antisymm
  · calc planarBottleneckDist A₁ A₂
        ≤ planarBottleneckDist A₁ B₁ + planarBottleneckDist B₁ A₂ :=
          planarBottleneckDist_triangle A₁ B₁ A₂
      _ ≤ planarBottleneckDist A₁ B₁ +
            (planarBottleneckDist B₁ B₂ + planarBottleneckDist B₂ A₂) :=
          add_le_add_right (planarBottleneckDist_triangle B₁ B₂ A₂) _
      _ = planarBottleneckDist B₁ B₂ := by
          rw [planarBottleneckDist_comm B₂ A₂, h₁, h₂]; ring
  · calc planarBottleneckDist B₁ B₂
        ≤ planarBottleneckDist B₁ A₁ + planarBottleneckDist A₁ B₂ :=
          planarBottleneckDist_triangle B₁ A₁ B₂
      _ ≤ planarBottleneckDist B₁ A₁ +
            (planarBottleneckDist A₁ A₂ + planarBottleneckDist A₂ B₂) :=
          add_le_add_right (planarBottleneckDist_triangle A₁ A₂ B₂) _
      _ = planarBottleneckDist A₁ A₂ := by
          rw [planarBottleneckDist_comm B₁ A₁, h₁, h₂]; ring

/-- Quotient metric space $\mathcal{D}_1 = \mathrm{RawPlanarDiagram}/{\sim}$ of finite planar
$\ell_1$ persistence diagrams modulo zero bottleneck distance. -/
def PlanarDiagramSpace : Type := Quotient instSetoidRawPlanarDiagram

/-- Definitional unfolding of `PlanarDiagramSpace`. -/
lemma planarDiagramSpace_def :
    PlanarDiagramSpace = Quotient instSetoidRawPlanarDiagram := rfl

namespace PlanarDiagramSpace

/-- Quotient class $[D] \in \mathcal{D}_1$ of any finite planar diagram
$D : \iota \to \mathbb{R} \times \mathbb{R}$, formed via `(Fintype.equivFin ι).symm`. -/
noncomputable def ofFamily [Fintype ι] (D : ι → ℝ × ℝ) : PlanarDiagramSpace :=
  Quotient.mk'' (⟨Fintype.card ι, D ∘ (Fintype.equivFin ι).symm⟩ : RawPlanarDiagram)

/-- Definitional unfolding of `PlanarDiagramSpace.ofFamily`. -/
lemma ofFamily_def [Fintype ι] (D : ι → ℝ × ℝ) :
    ofFamily D =
      Quotient.mk'' (⟨Fintype.card ι, D ∘ (Fintype.equivFin ι).symm⟩ : RawPlanarDiagram) := rfl

/-- Metric space structure on `PlanarDiagramSpace` with
$\mathrm{dist}([D_1], [D_2]) = d_B(D_1, D_2)$. -/
noncomputable instance instMetricSpace : MetricSpace PlanarDiagramSpace where
  dist := Quotient.lift₂ (fun x y : RawPlanarDiagram ↦ planarBottleneckDist x.2 y.2)
    fun _ _ _ _ hx hy ↦ by exact planarBottleneckDist_congr_of_eq_zero hx hy
  dist_self p := by
    induction p using Quotient.ind
    exact planarBottleneckDist_self _
  dist_comm p q := by
    induction p using Quotient.ind; induction q using Quotient.ind
    exact planarBottleneckDist_comm _ _
  dist_triangle p q r := by
    induction p using Quotient.ind; induction q using Quotient.ind
    induction r using Quotient.ind
    exact planarBottleneckDist_triangle _ _ _
  eq_of_dist_eq_zero {p q} h := by
    induction p using Quotient.ind; induction q using Quotient.ind
    exact Quotient.sound h

/-- Exact distance formula `dist (ofFamily D₁) (ofFamily D₂) = planarBottleneckDist D₁ D₂`. -/
@[simp, grind =]
theorem dist_ofFamily [Fintype ι₁] [Fintype ι₂] (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    dist (ofFamily D₁) (ofFamily D₂) = planarBottleneckDist D₁ D₂ := by
  change planarBottleneckDist (D₁ ∘ (Fintype.equivFin ι₁).symm)
    (D₂ ∘ (Fintype.equivFin ι₂).symm) = planarBottleneckDist D₁ D₂
  exact planarBottleneckDist_comp_equiv D₁ D₂ (Fintype.equivFin ι₁).symm (Fintype.equivFin ι₂).symm

/-- Equality criterion in `PlanarDiagramSpace`: `ofFamily D₁ = ofFamily D₂` iff
`planarBottleneckDist D₁ D₂ = 0`. -/
@[simp, grind =]
theorem ofFamily_eq_ofFamily_iff [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    ofFamily D₁ = ofFamily D₂ ↔ planarBottleneckDist D₁ D₂ = 0 := by
  rw [← dist_eq_zero, dist_ofFamily]

/-- `PlanarDiagramSpace` is nontrivial: $[\emptyset] \neq [\{\overline{1}\}]$. -/
instance instNontrivial : Nontrivial PlanarDiagramSpace := by
  refine ⟨ofFamily (isEmptyElim : Fin 0 → ℝ × ℝ), ofFamily (fun _ : Fin 1 ↦ yAxisPoint 1), ?_⟩
  rw [ne_eq, ofFamily_eq_ofFamily_iff]
  have h1 : (1 : ℝ) ≤ planarBottleneckDist (isEmptyElim : Fin 0 → ℝ × ℝ)
      (fun _ : Fin 1 ↦ yAxisPoint 1) := by
    rw [le_planarBottleneckDist_iff]
    intro m
    have hm0 : m.symm 0 = none := by
      rcases h : m.symm 0 with _ | i
      · rfl
      · exact Fin.elim0 i
    have hR := planarMatchingRightCost_le_planarMatchingCost
      (isEmptyElim : Fin 0 → ℝ × ℝ) (fun _ : Fin 1 ↦ yAxisPoint 1) m 0
    rw [planarMatchingRightCost_of_symm_eq_none _ _ _ hm0] at hR
    simpa using hR
  linarith

/-- Well-defined off-diagonal multiset invariant descended to `PlanarDiagramSpace`. -/
noncomputable def offDiagMultiset : PlanarDiagramSpace → Multiset (ℝ × ℝ) :=
  Quotient.lift (fun x : RawPlanarDiagram ↦ AlgebraicTopology.offDiagMultiset x.2)
    fun x y h ↦ (planarBottleneckDist_eq_zero_iff_offDiagMultiset_eq x.2 y.2).mp h

/-- Definitional unfolding of `PlanarDiagramSpace.offDiagMultiset`. -/
lemma offDiagMultiset_def' (p : PlanarDiagramSpace) :
    offDiagMultiset p =
      Quotient.lift (fun x : RawPlanarDiagram ↦ AlgebraicTopology.offDiagMultiset x.2)
        (fun x y h ↦ (planarBottleneckDist_eq_zero_iff_offDiagMultiset_eq x.2 y.2).mp h) p := rfl

/-- Evaluation of `PlanarDiagramSpace.offDiagMultiset` on a diagram class `ofFamily D`. -/
@[simp, grind =]
theorem offDiagMultiset_ofFamily [Fintype ι] (D : ι → ℝ × ℝ) :
    offDiagMultiset (ofFamily D) = AlgebraicTopology.offDiagMultiset D := by
  change AlgebraicTopology.offDiagMultiset (D ∘ (Fintype.equivFin ι).symm) =
    AlgebraicTopology.offDiagMultiset D
  rw [← planarBottleneckDist_eq_zero_iff_offDiagMultiset_eq,
    planarBottleneckDist_comp_equiv_left, planarBottleneckDist_self]

/-- The descended off-diagonal multiset map on `PlanarDiagramSpace` is injective. -/
theorem offDiagMultiset_injective : Function.Injective offDiagMultiset := by
  intro p q h
  induction p using Quotient.ind
  induction q using Quotient.ind
  exact Quotient.sound ((planarBottleneckDist_eq_zero_iff_offDiagMultiset_eq _ _).mpr h)

/-- Bijective reindexing preserves classes in `PlanarDiagramSpace`: $[D \circ e] = [D]$. -/
@[simp, grind =]
theorem ofFamily_comp_equiv [Fintype ι] [Fintype κ] (D : ι → ℝ × ℝ) (e : κ ≃ ι) :
    ofFamily (D ∘ e) = ofFamily D := by
  rw [ofFamily_eq_ofFamily_iff, planarBottleneckDist_comp_equiv_left, planarBottleneckDist_self]

/-- Appending any diagonal family preserves classes in `PlanarDiagramSpace`:
$[D \sqcup \Delta_K] = [D]$. -/
theorem ofFamily_sumElim_diagonal_right [Fintype ι] [Fintype κ] (D : ι → ℝ × ℝ)
    {ΔK : κ → ℝ × ℝ} (hΔ : ∀ k : κ, ΔK k ∈ Set.diagonal ℝ) :
    ofFamily (Sum.elim D ΔK) = ofFamily D := by
  rw [ofFamily_eq_ofFamily_iff, planarBottleneckDist_comm,
    planarBottleneckDist_sumElim_diagonal_right D D hΔ, planarBottleneckDist_self]

/-- The quotient map $D \mapsto [D]$ from $(\iota \to \mathbb{R} \times \mathbb{R}, L^\infty)$ to
`PlanarDiagramSpace` is $2$-Lipschitz. -/
theorem lipschitzWith_ofFamily [Fintype ι] :
    LipschitzWith 2 (ofFamily : (ι → ℝ × ℝ) → PlanarDiagramSpace) := by
  refine LipschitzWith.of_dist_le_mul fun D₁ D₂ ↦ ?_
  rw [NNReal.coe_ofNat, dist_ofFamily]
  refine (planarBottleneckDist_le_planarMatchingCost D₁ D₂ (PEquiv.refl ι)).trans ?_
  refine planarMatchingCost_le_of_bounds (mul_nonneg zero_le_two dist_nonneg)
    (fun i j hij ↦ ?_) (by simp) (by simp)
  simp only [PEquiv.refl_apply, Option.some.injEq] at hij; subst hij
  exact (planarL1Dist_le_two_mul_dist (D₁ i) (D₂ i)).trans
    (mul_le_mul_of_nonneg_left (dist_le_pi_dist D₁ D₂ i) zero_le_two)

/-- Direct-sum decomposition in `PlanarDiagramSpace` for `Submodule.BirthElderPairing`:
$[P_1 \oplus P_2] = [P_1 \sqcup P_2]$. -/
theorem ofFamily_birthElderPairing_directSum {K Z₁ Z₂ : Type*} [DivisionRing K]
    [AddCommGroup Z₁] [Module K Z₁] [FiniteDimensional K Z₁]
    [AddCommGroup Z₂] [Module K Z₂] [FiniteDimensional K Z₂] {m : ℕ}
    (P₁ : Submodule.BirthElderPairing K Z₁ m) (P₂ : Submodule.BirthElderPairing K Z₂ m)
    (h : P₁.stepThreshold = P₂.stepThreshold) :
    ofFamily (P₁.directSum P₂ h).pointFamily =
      ofFamily (Sum.elim P₁.pointFamily P₂.pointFamily) := by
  have heq : Sum.elim P₁.pointFamily P₂.pointFamily =
      (P₁.directSum P₂ h).pointFamily ∘
        (Submodule.FiniteFiltration.stepSlotProdEquiv P₁.filtration P₂.filtration).symm :=
    funext fun x ↦ (P₁.pointFamily_directSum_symm P₂ h x).symm
  exact heq ▸
    (ofFamily_comp_equiv (P₁.directSum P₂ h).pointFamily
      (Submodule.FiniteFiltration.stepSlotProdEquiv P₁.filtration P₂.filtration).symm).symm

/-- Direct-sum decomposition in `PlanarDiagramSpace` for `Submodule.DeathElderPairing`:
$[P_1 \oplus P_2] = [P_1 \sqcup P_2]$. -/
theorem ofFamily_deathElderPairing_directSum {K Z₁ Z₂ : Type*} [DivisionRing K]
    [AddCommGroup Z₁] [Module K Z₁] [FiniteDimensional K Z₁]
    [AddCommGroup Z₂] [Module K Z₂] [FiniteDimensional K Z₂] {m : ℕ}
    (P₁ : Submodule.DeathElderPairing K Z₁ m) (P₂ : Submodule.DeathElderPairing K Z₂ m)
    (h : P₁.stepThreshold = P₂.stepThreshold) :
    ofFamily (P₁.directSum P₂ h).pointFamily =
      ofFamily (Sum.elim P₁.pointFamily P₂.pointFamily) := by
  have heq : Sum.elim P₁.pointFamily P₂.pointFamily =
      (P₁.directSum P₂ h).pointFamily ∘
        (Submodule.FiniteFiltration.stepSlotProdEquiv P₁.filtration P₂.filtration).symm :=
    funext fun x ↦ (P₁.pointFamily_directSum_symm P₂ h x).symm
  exact heq ▸
    (ofFamily_comp_equiv (P₁.directSum P₂ h).pointFamily
      (Submodule.FiniteFiltration.stepSlotProdEquiv P₁.filtration P₂.filtration).symm).symm

end PlanarDiagramSpace

end DiagramSpace

end AlgebraicTopology

/-! ### Minimax Hausdorff distance formulas on bounded and compact subsets -/

namespace Metric

/-- In any pseudometric space $M$, the Hausdorff distance between nonempty bounded subsets
$A, B \subseteq M$ equals $\max(\sup_{x \in A} \mathrm{infDist}(x, B),
\sup_{y \in B} \mathrm{infDist}(y, A))$. -/
theorem hausdorffDist_eq_max_sSup_infDist {M : Type*} [PseudoMetricSpace M] {A B : Set M}
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hbA : Bornology.IsBounded A) (hbB : Bornology.IsBounded B) :
    hausdorffDist A B =
      max (sSup ((fun x ↦ infDist x B) '' A)) (sSup ((fun y ↦ infDist y A) '' B)) := by
  have hfinAB : hausdorffEDist A B ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded hA hB hbA hbB
  have hfinBA : hausdorffEDist B A ≠ ⊤ := hausdorffEDist_comm (s := A) (t := B) ▸ hfinAB
  have hleA : ∀ x ∈ A, infDist x B ≤ hausdorffDist A B :=
    fun x hx ↦ infDist_le_hausdorffDist_of_mem hx hfinAB
  have hleB : ∀ y ∈ B, infDist y A ≤ hausdorffDist A B := fun y hy ↦ by
    rw [hausdorffDist_comm]; exact infDist_le_hausdorffDist_of_mem hy hfinBA
  have hBddA : BddAbove ((fun x ↦ infDist x B) '' A) :=
    ⟨hausdorffDist A B, by rintro _ ⟨x, hx, rfl⟩; exact hleA x hx⟩
  have hBddB : BddAbove ((fun y ↦ infDist y A) '' B) :=
    ⟨hausdorffDist A B, by rintro _ ⟨y, hy, rfl⟩; exact hleB y hy⟩
  apply le_antisymm
  · obtain ⟨x₀, hx₀⟩ := hA
    have h0 : 0 ≤ max (sSup ((fun x ↦ infDist x B) '' A)) (sSup ((fun y ↦ infDist y A) '' B)) :=
      (infDist_nonneg.trans (le_csSup hBddA ⟨x₀, hx₀, rfl⟩)).trans (le_max_left _ _)
    exact hausdorffDist_le_of_infDist h0
      (fun x hx ↦ (le_csSup hBddA ⟨x, hx, rfl⟩).trans (le_max_left _ _))
      (fun y hy ↦ (le_csSup hBddB ⟨y, hy, rfl⟩).trans (le_max_right _ _))
  · exact max_le
      (csSup_le (hA.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hleA x hx))
      (csSup_le (hB.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hleB y hy))

/-- For continuous maps $\Phi_1 : X_1 \to M$ and $\Phi_2 : X_2 \to M$ from nonempty compact spaces
into a pseudometric space $M$, the Hausdorff distance between their ranges is given by the minimax
formula over $X_1$ and $X_2$. -/
theorem hausdorffDist_range_eq_max_sSup_sInf {M X₁ X₂ : Type*} [PseudoMetricSpace M]
    [TopologicalSpace X₁] [CompactSpace X₁] [Nonempty X₁]
    [TopologicalSpace X₂] [CompactSpace X₂] [Nonempty X₂]
    {Φ₁ : X₁ → M} {Φ₂ : X₂ → M} (hΦ₁ : Continuous Φ₁) (hΦ₂ : Continuous Φ₂) :
    hausdorffDist (Set.range Φ₁) (Set.range Φ₂) =
      max (sSup ((fun x₁ ↦ sInf ((fun x₂ ↦ dist (Φ₁ x₁) (Φ₂ x₂)) '' Set.univ)) '' Set.univ))
        (sSup ((fun x₂ ↦ sInf ((fun x₁ ↦ dist (Φ₁ x₁) (Φ₂ x₂)) '' Set.univ)) '' Set.univ)) := by
  have hc₁ : IsCompact (Set.range Φ₁) := Set.image_univ (f := Φ₁) ▸ isCompact_univ.image hΦ₁
  have hc₂ : IsCompact (Set.range Φ₂) := Set.image_univ (f := Φ₂) ▸ isCompact_univ.image hΦ₂
  rw [hausdorffDist_eq_max_sSup_infDist (Set.range_nonempty Φ₁) (Set.range_nonempty Φ₂)
    hc₁.isBounded hc₂.isBounded]
  have hinf₁ (x₁ : X₁) :
      infDist (Φ₁ x₁) (Set.range Φ₂) = sInf ((fun x₂ ↦ dist (Φ₁ x₁) (Φ₂ x₂)) '' Set.univ) := by
    have himg : (dist (Φ₁ x₁) ·) '' Set.range Φ₂ =
        (fun x₂ ↦ dist (Φ₁ x₁) (Φ₂ x₂)) '' Set.univ := by ext r; simp
    rw [← himg, (isGLB_infDist (Set.range_nonempty Φ₂)).sInf_eq]
  have hinf₂ (x₂ : X₂) :
      infDist (Φ₂ x₂) (Set.range Φ₁) = sInf ((fun x₁ ↦ dist (Φ₁ x₁) (Φ₂ x₂)) '' Set.univ) := by
    have himg : (dist (Φ₂ x₂) ·) '' Set.range Φ₁ =
        (fun x₁ ↦ dist (Φ₁ x₁) (Φ₂ x₂)) '' Set.univ := by ext r; simp [dist_comm]
    rw [← himg, (isGLB_infDist (Set.range_nonempty Φ₁)).sInf_eq]
  have hsup₁ : (fun x ↦ infDist x (Set.range Φ₂)) '' Set.range Φ₁ =
      (fun x₁ ↦ sInf ((fun x₂ ↦ dist (Φ₁ x₁) (Φ₂ x₂)) '' Set.univ)) '' Set.univ := by
    ext r; simp [hinf₁]
  have hsup₂ : (fun y ↦ infDist y (Set.range Φ₁)) '' Set.range Φ₂ =
      (fun x₂ ↦ sInf ((fun x₁ ↦ dist (Φ₁ x₁) (Φ₂ x₂)) '' Set.univ)) '' Set.univ := by
    ext r; simp [hinf₂]
  rw [hsup₁, hsup₂]

end Metric

namespace AlgebraicTopology

namespace PlanarDiagramSpace

/-- Specialization of `Metric.hausdorffDist_eq_max_sSup_infDist` to nonempty bounded subsets of
`PlanarDiagramSpace`. -/
theorem hausdorffDist_eq_max_sSup_infDist {A B : Set PlanarDiagramSpace}
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hbA : Bornology.IsBounded A) (hbB : Bornology.IsBounded B) :
    Metric.hausdorffDist A B =
      max (sSup ((fun x ↦ Metric.infDist x B) '' A))
        (sSup ((fun y ↦ Metric.infDist y A) '' B)) :=
  Metric.hausdorffDist_eq_max_sSup_infDist hA hB hbA hbB

/-- Specialization of `Metric.hausdorffDist_range_eq_max_sSup_sInf` to continuous families of
persistence diagrams in `PlanarDiagramSpace` parametrized by nonempty compact spaces. -/
theorem hausdorffDist_range_eq_max_sSup_sInf {X₁ X₂ : Type*}
    [TopologicalSpace X₁] [CompactSpace X₁] [Nonempty X₁]
    [TopologicalSpace X₂] [CompactSpace X₂] [Nonempty X₂]
    {Φ₁ : X₁ → PlanarDiagramSpace} {Φ₂ : X₂ → PlanarDiagramSpace}
    (hΦ₁ : Continuous Φ₁) (hΦ₂ : Continuous Φ₂) :
    Metric.hausdorffDist (Set.range Φ₁) (Set.range Φ₂) =
      max (sSup ((fun x₁ ↦ sInf ((fun x₂ ↦ dist (Φ₁ x₁) (Φ₂ x₂)) '' Set.univ)) '' Set.univ))
        (sSup ((fun x₂ ↦ sInf ((fun x₁ ↦ dist (Φ₁ x₁) (Φ₂ x₂)) '' Set.univ)) '' Set.univ)) :=
  Metric.hausdorffDist_range_eq_max_sSup_sInf hΦ₁ hΦ₂

end PlanarDiagramSpace

end AlgebraicTopology
