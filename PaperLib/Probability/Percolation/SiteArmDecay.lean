module

public import PaperLib.Probability.Percolation.PlanarDuality
public import PaperLib.Probability.SpinGlassConformalKPZ.TriangularArm

/-!
# Internal Vertex Boundaries and Critical Planar Site Percolation One-Arm Decay

This module develops internal vertex boundaries of finite vertex subsets in locally finite simple
graphs (`SimpleGraph.internalBoundary`), closed $\ell_\infty$ balls and spheres on
$\mathbb{Z} \times \mathbb{Z}$ (`Combinatorics.Grid.gridInfBall`,
`Combinatorics.Grid.gridInfSphere`), finite-box site-percolation one-arm events
(`SimpleGraph.siteArmEvent`, `Combinatorics.Grid.gridSiteArmEvent`,
`SimpleGraph.intLatticeArmEvent`), and exponential-in-scale-ratio decay at critical density
$p = 1/2$ on the square lattice $\mathbb{Z}^2$ via comparison with the triangular lattice
six-strip blocking bound.

## Main declarations

- `SimpleGraph.internalBoundary`, `SimpleGraph.mem_internalBoundary`,
  `SimpleGraph.internalBoundary_subset`, `SimpleGraph.internalBoundary_map`: internal vertex
  boundary of a finite vertex subset in a locally finite graph.
- `Combinatorics.Grid.internalBoundary_intLInfBall`, `Combinatorics.Grid.gridInfBall`,
  `Combinatorics.Grid.gridInfSphere`, `Combinatorics.Grid.internalBoundary_gridInfBall`: exact
  identification of internal boundaries of integer $\ell_\infty$ boxes with $\ell_\infty$ spheres.
- `SimpleGraph.siteArmEvent`, `SimpleGraph.mem_siteArmEvent_iff_induce_siteCluster`,
  `SimpleGraph.measurableSet_siteArmEvent`, `SimpleGraph.isUpperSet_siteArmEvent`,
  `SimpleGraph.siteMeasure_real_siteArmEvent_map_iso`: graph-agnostic finite-box site-percolation
  one-arm events, cluster equivalence, measurability, monotonicity, and isomorphism invariance.
- `Combinatorics.Grid.gridSiteArmEvent`, `SimpleGraph.intLatticeArmEvent`,
  `Combinatorics.Grid.gridSiteArmEvent_subset_hexArmEvent`,
  `Combinatorics.Grid.siteMeasure_real_gridSiteArmEvent_pow_le_of_le`,
  `Combinatorics.Grid.siteMeasure_real_gridSiteArmEvent_pow_le`,
  `Combinatorics.Grid.tendsto_siteMeasure_real_gridSiteArmEvent_zero`,
  `SimpleGraph.tendsto_siteMeasure_real_intLatticeArmEvent_zero`: critical $p = 1/2$ one-arm
  upper bound $(1 - c_0)^K$ for $4^K \le L$ and vanishing limit as $L \to \infty$ on $\mathbb{Z}^2$,
  together with $L = 0$ and $p \in \{0, 1\}$ boundary and sharpness witnesses.

## References

* Paulo C. Lima, Riccardo Mariani, Aldo Procacci, Benedetto Scoppola, *The Blume-Emery-Griffiths
  model at the FAD and AD interfaces*, arXiv:2207.09583 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

section InternalBoundaryAndGridBox

namespace SimpleGraph

variable {V : Type*}

/-- The internal vertex boundary $\partial_{\mathrm{int}} S$ of a finite subset $S \subseteq V$ in
a locally finite simple graph $G$: vertices in $S$ adjacent to at least one vertex outside $S$. -/
def internalBoundary (G : SimpleGraph V) [G.LocallyFinite] [DecidableEq V] (S : Finset V) :
    Finset V :=
  S.filter fun x ↦ ∃ y ∈ G.neighborFinset x, y ∉ S

/-- Definitional expansion of `SimpleGraph.internalBoundary`. -/
lemma internalBoundary_def (G : SimpleGraph V) [G.LocallyFinite] [DecidableEq V] (S : Finset V) :
    G.internalBoundary S = S.filter fun x ↦ ∃ y ∈ G.neighborFinset x, y ∉ S := rfl

/-- Membership characterization for `SimpleGraph.internalBoundary`. -/
@[simp, grind =]
lemma mem_internalBoundary {G : SimpleGraph V} [G.LocallyFinite] [DecidableEq V]
    {S : Finset V} {x : V} :
    x ∈ G.internalBoundary S ↔ x ∈ S ∧ ∃ y : V, G.Adj x y ∧ y ∉ S := by
  rw [internalBoundary_def, Finset.mem_filter]
  exact and_congr_right fun _ ↦
    exists_congr fun y ↦ and_congr_left fun _ ↦ mem_neighborFinset G x y

/-- Every vertex of `G.internalBoundary S` lies in `S`. -/
lemma internalBoundary_subset (G : SimpleGraph V) [G.LocallyFinite] [DecidableEq V]
    (S : Finset V) : G.internalBoundary S ⊆ S :=
  Finset.filter_subset _ S

/-- The internal vertex boundary of the empty set is empty. -/
@[simp]
lemma internalBoundary_empty (G : SimpleGraph V) [G.LocallyFinite] [DecidableEq V] :
    G.internalBoundary ∅ = ∅ := by
  ext x; simp

/-- Internal vertex boundaries commute with graph isomorphisms. -/
lemma internalBoundary_map {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] [DecidableEq V] [DecidableEq W]
    (e : G ≃g H) (S : Finset V) :
    (G.internalBoundary S).map e.toEquiv.toEmbedding =
      H.internalBoundary (S.map e.toEquiv.toEmbedding) := by
  ext w
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv, mem_internalBoundary]
  constructor
  · rintro ⟨x, ⟨hx, y, hxy, hy⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, e y, e.map_adj_iff.mpr hxy, fun hz ↦ ?_⟩
    obtain ⟨z, hzS, hze⟩ := hz
    exact hy ((e.injective hze) ▸ hzS)
  · rintro ⟨⟨x, hx, rfl⟩, z, hxz, hz⟩
    exact ⟨x, ⟨hx, e.symm z, e.map_adj_iff.mp (by simpa using hxz),
      fun hy ↦ hz ⟨e.symm z, hy, by simp⟩⟩, rfl⟩

end SimpleGraph

namespace Combinatorics.Grid

open SimpleGraph

/-- In `SimpleGraph.intLatticeGraph d` ($d \ge 1$), the internal vertex boundary of the closed
$\ell_\infty$ box $B^\infty_L(c)$ equals the $\ell_\infty$ sphere $S^\infty_L(c)$. -/
theorem internalBoundary_intLInfBall {d : ℕ} (hd : 1 ≤ d) (c : Fin d → ℤ) (L : ℕ) :
    (intLatticeGraph d).internalBoundary (intLInfBall c L) = intLInfSphere c L := by
  ext x
  rw [mem_internalBoundary, mem_intLInfBall, mem_intLInfSphere]
  constructor
  · rintro ⟨hx, y, hadj, hy⟩
    rw [mem_intLInfBall] at hy
    have hstep := intLInfDist_le_add_one_of_adj c hadj.symm
    omega
  · intro hEq
    refine ⟨hEq.le, ?_⟩
    obtain ⟨i, hi⟩ := exists_natAbs_eq_intLInfNorm (Nat.pos_of_ne_zero (by omega)) (c - x)
    rw [← intLInfDist_def, hEq, Pi.sub_apply] at hi
    let step : ℤ := if c i ≤ x i then 1 else -1
    let y : Fin d → ℤ := x + intAxisPoint d i step
    have hadj : (intLatticeGraph d).Adj x y := by
      rw [intLatticeGraph_adj_iff_exists_unique_coord]
      refine ⟨i, fun j hj ↦ by simp [y, hj], ?_⟩
      simp only [y, Pi.add_apply, intAxisPoint_apply_self, sub_add_cancel_left, abs_neg, step]
      split_ifs <;> norm_num
    refine ⟨y, hadj, fun hy ↦ ?_⟩
    rw [mem_intLInfBall, intLInfDist_le_iff] at hy
    have hyi := hy i
    have hyi_val : y i = x i + step := by simp [y]
    rw [hyi_val] at hyi
    dsimp only [step] at hyi
    split_ifs at hyi <;> omega

/-- The finite closed square box $[c_1 - L, c_1 + L] \times [c_2 - L, c_2 + L]$ in
$\mathbb{Z} \times \mathbb{Z}$. -/
def gridInfBall (c : ℤ × ℤ) (L : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (c.1 - (L : ℤ)) (c.1 + (L : ℤ)) ×ˢ Finset.Icc (c.2 - (L : ℤ)) (c.2 + (L : ℤ))

/-- Definitional expansion of `Combinatorics.Grid.gridInfBall`. -/
lemma gridInfBall_def (c : ℤ × ℤ) (L : ℕ) :
    gridInfBall c L =
      Finset.Icc (c.1 - (L : ℤ)) (c.1 + (L : ℤ)) ×ˢ
        Finset.Icc (c.2 - (L : ℤ)) (c.2 + (L : ℤ)) := rfl

/-- Membership characterization for `Combinatorics.Grid.gridInfBall`. -/
@[simp, grind =]
lemma mem_gridInfBall {c u : ℤ × ℤ} {L : ℕ} :
    u ∈ gridInfBall c L ↔ max (c.1 - u.1).natAbs (c.2 - u.2).natAbs ≤ L := by
  rw [gridInfBall_def, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  omega

/-- Every center belongs to its own `gridInfBall`. -/
lemma self_mem_gridInfBall (c : ℤ × ℤ) (L : ℕ) : c ∈ gridInfBall c L := by
  simp

/-- The radius-$0$ square box around $c$ is the singleton $\{c\}$. -/
@[simp]
lemma gridInfBall_zero (c : ℤ × ℤ) : gridInfBall c 0 = {c} := by
  ext u
  simp only [mem_gridInfBall, Nat.le_zero, Finset.mem_singleton, Prod.ext_iff]
  omega

/-- Cardinality of `gridInfBall c L` is $(2L + 1)^2$. -/
@[simp]
lemma card_gridInfBall (c : ℤ × ℤ) (L : ℕ) :
    (gridInfBall c L).card = (2 * L + 1) ^ 2 := by
  rw [gridInfBall_def, Finset.card_product, Int.card_Icc, Int.card_Icc]
  have h1 : (c.1 + (L : ℤ) + 1 - (c.1 - (L : ℤ))).toNat = 2 * L + 1 := by omega
  have h2 : (c.2 + (L : ℤ) + 1 - (c.2 - (L : ℤ))).toNat = 2 * L + 1 := by omega
  rw [h1, h2, sq]

/-- The $\ell_\infty$ sphere $\{u \in \mathbb{Z}^2 \mid \max(|c_1 - u_1|, |c_2 - u_2|) = L\}$
around $c \in \mathbb{Z} \times \mathbb{Z}$. -/
def gridInfSphere (c : ℤ × ℤ) (L : ℕ) : Finset (ℤ × ℤ) :=
  (gridInfBall c L).filter fun u ↦ max (c.1 - u.1).natAbs (c.2 - u.2).natAbs = L

/-- Definitional expansion of `Combinatorics.Grid.gridInfSphere`. -/
lemma gridInfSphere_def (c : ℤ × ℤ) (L : ℕ) :
    gridInfSphere c L =
      (gridInfBall c L).filter fun u ↦ max (c.1 - u.1).natAbs (c.2 - u.2).natAbs = L := rfl

/-- Membership characterization for `Combinatorics.Grid.gridInfSphere`. -/
@[simp, grind =]
lemma mem_gridInfSphere {c u : ℤ × ℤ} {L : ℕ} :
    u ∈ gridInfSphere c L ↔ max (c.1 - u.1).natAbs (c.2 - u.2).natAbs = L := by
  rw [gridInfSphere_def, Finset.mem_filter, mem_gridInfBall]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.le, h⟩⟩

/-- Every $\ell_\infty$ sphere in $\mathbb{Z}^2$ lies inside the corresponding closed box. -/
lemma gridInfSphere_subset_gridInfBall (c : ℤ × ℤ) (L : ℕ) :
    gridInfSphere c L ⊆ gridInfBall c L :=
  Finset.filter_subset _ _

/-- The radius-$0$ square sphere around $c$ is the singleton $\{c\}$. -/
@[simp]
lemma gridInfSphere_zero (c : ℤ × ℤ) : gridInfSphere c 0 = {c} := by
  ext u
  simp only [mem_gridInfSphere, Finset.mem_singleton, Prod.ext_iff]
  omega

/-- Transport of `gridInfBall` along `gridGraphZ2IsoIntLatticeTwo`. -/
lemma map_gridGraphZ2IsoIntLatticeTwo_gridInfBall (c : ℤ × ℤ) (L : ℕ) :
    (gridInfBall c L).map gridGraphZ2IsoIntLatticeTwo.toEquiv.toEmbedding =
      intLInfBall (gridGraphZ2IsoIntLatticeTwo c) L := by
  ext f
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
  rw [mem_intLInfBall, intLInfDist_le_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩ i
    rw [mem_gridInfBall] at hu
    fin_cases i <;> simp <;> omega
  · intro hall
    refine ⟨gridGraphZ2IsoIntLatticeTwo.symm f, ?_, gridGraphZ2IsoIntLatticeTwo.apply_symm_apply f⟩
    have h0 := hall 0
    have h1 := hall 1
    simp only [gridGraphZ2IsoIntLatticeTwo_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1
    rw [mem_gridInfBall]
    simp only [gridGraphZ2IsoIntLatticeTwo_symm_apply]
    omega

/-- Transport of `gridInfSphere` along `gridGraphZ2IsoIntLatticeTwo`. -/
lemma map_gridGraphZ2IsoIntLatticeTwo_gridInfSphere (c : ℤ × ℤ) (L : ℕ) :
    (gridInfSphere c L).map gridGraphZ2IsoIntLatticeTwo.toEquiv.toEmbedding =
      intLInfSphere (gridGraphZ2IsoIntLatticeTwo c) L := by
  ext f
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
  rw [mem_intLInfSphere]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [mem_gridInfSphere] at hu
    apply le_antisymm
    · rw [intLInfDist_le_iff]
      intro i
      fin_cases i <;> simp <;> omega
    · have h0 : (c.1 - u.1).natAbs ≤
          intLInfDist (gridGraphZ2IsoIntLatticeTwo c) (gridGraphZ2IsoIntLatticeTwo u) := by
        simpa [intLInfDist_def] using
          natAbs_le_intLInfNorm (gridGraphZ2IsoIntLatticeTwo c - gridGraphZ2IsoIntLatticeTwo u) 0
      have h1 : (c.2 - u.2).natAbs ≤
          intLInfDist (gridGraphZ2IsoIntLatticeTwo c) (gridGraphZ2IsoIntLatticeTwo u) := by
        simpa [intLInfDist_def] using
          natAbs_le_intLInfNorm (gridGraphZ2IsoIntLatticeTwo c - gridGraphZ2IsoIntLatticeTwo u) 1
      omega
  · intro hdist
    refine ⟨gridGraphZ2IsoIntLatticeTwo.symm f, ?_, gridGraphZ2IsoIntLatticeTwo.apply_symm_apply f⟩
    rw [mem_gridInfSphere]
    have h0 : ((gridGraphZ2IsoIntLatticeTwo c - f) 0).natAbs ≤ L := by
      simpa [← hdist, intLInfDist_def] using
        natAbs_le_intLInfNorm (gridGraphZ2IsoIntLatticeTwo c - f) 0
    have h1 : ((gridGraphZ2IsoIntLatticeTwo c - f) 1).natAbs ≤ L := by
      simpa [← hdist, intLInfDist_def] using
        natAbs_le_intLInfNorm (gridGraphZ2IsoIntLatticeTwo c - f) 1
    obtain ⟨i, hi⟩ := exists_natAbs_eq_intLInfNorm (by decide : 0 < 2)
      (gridGraphZ2IsoIntLatticeTwo c - f)
    rw [← intLInfDist_def, hdist] at hi
    simp only [Pi.sub_apply, gridGraphZ2IsoIntLatticeTwo_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1
    simp only [gridGraphZ2IsoIntLatticeTwo_symm_apply]
    fin_cases i <;> simp at hi <;> omega

/-- In `Combinatorics.Grid.gridGraphZ2`, the internal vertex boundary of `gridInfBall c L` equals
`gridInfSphere c L`. -/
theorem internalBoundary_gridInfBall (c : ℤ × ℤ) (L : ℕ) :
    gridGraphZ2.internalBoundary (gridInfBall c L) = gridInfSphere c L := by
  apply Finset.map_injective gridGraphZ2IsoIntLatticeTwo.toEquiv.toEmbedding
  rw [internalBoundary_map, map_gridGraphZ2IsoIntLatticeTwo_gridInfBall,
    map_gridGraphZ2IsoIntLatticeTwo_gridInfSphere]
  exact internalBoundary_intLInfBall (by decide) _ L

end Combinatorics.Grid

end InternalBoundaryAndGridBox

section SiteArmEvents

namespace SimpleGraph

open MeasureTheory ProbabilityTheory

private def walk_induce_of_support_mem {V : Type*} {G : SimpleGraph V} {B : Finset V} :
    ∀ {u v : V} (w : G.Walk u v) (hu : u ∈ B) (hv : v ∈ B),
      (∀ p ∈ w.support, p ∈ B) → (G.induce (B : Set V)).Walk ⟨u, hu⟩ ⟨v, hv⟩
  | _, _, .nil, _, _, _ => .nil
  | u, _, .cons (v := y) hadj q, hu, hv, hsupp =>
      have hy : y ∈ B := hsupp y (Walk.support_cons hadj q ▸
        List.mem_cons_of_mem u q.start_mem_support)
      have hadj' : (G.induce (B : Set V)).Adj ⟨u, hu⟩ ⟨y, hy⟩ := induce_adj.mpr hadj
      Walk.cons hadj' (walk_induce_of_support_mem q hy hv fun p hp ↦
        hsupp p (Walk.support_cons hadj q ▸ List.mem_cons_of_mem u hp))

private lemma mem_support_walk_induce_of_support_mem {V : Type*} {G : SimpleGraph V}
    {B : Finset V} :
    ∀ {u v : V} (w : G.Walk u v) (hu : u ∈ B) (hv : v ∈ B)
      (hsupp : ∀ p ∈ w.support, p ∈ B) {x : ↥(B : Set V)},
      x ∈ (walk_induce_of_support_mem w hu hv hsupp).support → x.val ∈ w.support
  | _, _, .nil, _, _, _, x, hx => by
      dsimp only [walk_induce_of_support_mem] at hx
      rw [Walk.support_nil, List.mem_singleton] at hx
      rw [hx]
      exact Walk.start_mem_support _
  | _, _, .cons hadj q, _, hv, hsupp, x, hx => by
      dsimp only [walk_induce_of_support_mem] at hx
      rw [Walk.support_cons] at hx ⊢
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _
          (mem_support_walk_induce_of_support_mem q _ hv _ hx')

/-- Finite-box site-percolation arm event $\{c \to T \text{ within } B\}$ on a simple graph $G$:
there exists a target site $v \in T$ and a walk in $G$ from $c$ to $v$ supported inside $B$ along
which every vertex is open (`true`). -/
def siteArmEvent {V : Type*} (G : SimpleGraph V) (B T : Finset V) (c : V) :
    Set (V → Bool) :=
  {σ | ∃ v ∈ T, ∃ w : G.Walk c v, ∀ p ∈ w.support, p ∈ B ∧ σ p = true}

/-- Definitional expansion of `SimpleGraph.siteArmEvent`. -/
lemma siteArmEvent_def {V : Type*} (G : SimpleGraph V) (B T : Finset V) (c : V) :
    G.siteArmEvent B T c =
      {σ | ∃ v ∈ T, ∃ w : G.Walk c v, ∀ p ∈ w.support, p ∈ B ∧ σ p = true} := rfl

/-- Membership characterization for `SimpleGraph.siteArmEvent`. -/
@[simp, grind =]
lemma mem_siteArmEvent {V : Type*} {G : SimpleGraph V} {B T : Finset V} {c : V}
    {σ : V → Bool} :
    σ ∈ G.siteArmEvent B T c ↔
      ∃ v ∈ T, ∃ w : G.Walk c v, ∀ p ∈ w.support, p ∈ B ∧ σ p = true := Iff.rfl

/-- Cluster characterization of `SimpleGraph.siteArmEvent`: for $c \in B$, a configuration lies in
`G.siteArmEvent B T c` if and only if the open site cluster of $c$ in $G[B]$ intersects $T$. -/
theorem mem_siteArmEvent_iff_induce_siteCluster {V : Type*} {G : SimpleGraph V}
    {B T : Finset V} {c : V} (hc : c ∈ B) {σ : V → Bool} :
    σ ∈ G.siteArmEvent B T c ↔
      ∃ v ∈ T, ∃ hv : v ∈ B,
        (⟨v, hv⟩ : ↥(B : Set V)) ∈
          (G.induce (B : Set V)).siteCluster (fun x ↦ σ x.val) ⟨c, hc⟩ := by
  constructor
  · rintro ⟨v, hvT, w, hw⟩
    have hvB : v ∈ B := (hw v w.end_mem_support).1
    refine ⟨v, hvT, hvB, (mem_siteCluster_iff_exists_walk _ _ _ _).mpr ?_⟩
    exact ⟨walk_induce_of_support_mem w hc hvB fun p hp ↦ (hw p hp).1, fun x hx ↦
      (hw x.val (mem_support_walk_induce_of_support_mem w hc hvB _ hx)).2⟩
  · rintro ⟨v, hvT, hvB, hvcl⟩
    obtain ⟨w, hw⟩ := (mem_siteCluster_iff_exists_walk _ _ _ _).mp hvcl
    refine ⟨v, hvT, w.map ⟨Subtype.val, fun h ↦ h⟩, fun p hp ↦ ?_⟩
    rw [Walk.support_map, List.mem_map] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    exact ⟨x.property, hw x hx⟩

/-- `SimpleGraph.siteArmEvent` is an increasing (upper) event in the site configuration. -/
theorem isUpperSet_siteArmEvent {V : Type*} (G : SimpleGraph V) (B T : Finset V) (c : V) :
    IsUpperSet (G.siteArmEvent B T c) := by
  rintro σ₁ σ₂ hle ⟨v, hv, w, hw⟩
  refine ⟨v, hv, w, fun p hp ↦ ⟨(hw p hp).1, ?_⟩⟩
  have hle_p := hle p
  rw [(hw p hp).2] at hle_p
  exact Bool.eq_true_of_true_le hle_p

/-- `SimpleGraph.siteArmEvent` depends only on the finite box $B$ and is therefore measurable on
`V → Bool` without any countability hypothesis on $V$. -/
theorem measurableSet_siteArmEvent {V : Type*} (G : SimpleGraph V) (B T : Finset V) (c : V) :
    MeasurableSet (G.siteArmEvent B T c) := by
  have : Finite ↥(B : Set V) := Finset.finite_toSet B
  have hpre : G.siteArmEvent B T c =
      (B : Set V).domRestrict ⁻¹' ((B : Set V).domRestrict '' G.siteArmEvent B T c) := by
    ext σ
    refine ⟨fun hσ ↦ ⟨σ, hσ, rfl⟩, fun ⟨σ', hσ', hEq⟩ ↦ ?_⟩
    obtain ⟨v, hv, w, hw⟩ := hσ'
    refine ⟨v, hv, w, fun p hp ↦ ⟨(hw p hp).1, ?_⟩⟩
    have hp_eq : σ' p = σ p := congr_fun hEq ⟨p, (hw p hp).1⟩
    rw [← hp_eq, (hw p hp).2]
  rw [hpre]
  exact (Measurable.of_eval fun x : ↥(B : Set V) ↦ measurable_pi_apply x.val)
    (Set.Countable.measurableSet (Set.to_countable _))

/-- Isomorphism invariance of `SimpleGraph.siteArmEvent`. -/
theorem mem_siteArmEvent_map_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (B T : Finset V) (c : V) (σ : W → Bool) :
    σ ∈ H.siteArmEvent (B.map e.toEquiv.toEmbedding) (T.map e.toEquiv.toEmbedding) (e c) ↔
      (fun v ↦ σ (e v)) ∈ G.siteArmEvent B T c := by
  constructor
  · rintro ⟨v', hv', w', hw'⟩
    obtain ⟨v, hvT, rfl⟩ := Finset.mem_map.mp hv'
    refine ⟨v, hvT, (w'.map e.symm.toHom).copy (e.symm_apply_apply c) (e.symm_apply_apply v),
      fun p hp ↦ ?_⟩
    rw [Walk.support_copy, Walk.support_map, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    obtain ⟨hqB, hqσ⟩ := hw' q hq
    obtain ⟨r, hrB, hr_eq⟩ := Finset.mem_map.mp hqB
    refine ⟨?_, ?_⟩
    · simp only [Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv] at hr_eq
      simpa [← hr_eq] using hrB
    · simpa [RelIso.apply_symm_apply] using hqσ
  · rintro ⟨v, hvT, w, hw⟩
    refine ⟨e v, Finset.mem_map.mpr ⟨v, hvT, rfl⟩, w.map e.toHom, fun q hq ↦ ?_⟩
    rw [Walk.support_map, List.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact ⟨Finset.mem_map.mpr ⟨p, (hw p hp).1, rfl⟩, (hw p hp).2⟩

/-- Pushing forward `SimpleGraph.siteMeasure` along a graph isomorphism preserves finite-box
one-arm probabilities. -/
theorem siteMeasure_real_siteArmEvent_map_iso {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (B T : Finset V) (c : V) (p : unitInterval) :
    (H.siteMeasure p).real
        (H.siteArmEvent (B.map e.toEquiv.toEmbedding) (T.map e.toEquiv.toEmbedding) (e c)) =
      (G.siteMeasure p).real (G.siteArmEvent B T c) := by
  let pull : (W → Bool) → (V → Bool) := fun σ v ↦ σ (e v)
  have hpull_meas : Measurable pull := Measurable.of_eval fun v ↦ measurable_pi_apply (e v)
  have hmap : (H.siteMeasure p).map pull = G.siteMeasure p := by
    rw [siteMeasure_def, siteMeasure_def]
    exact map_precomp_bernoulliHomMeasure e.injective p
  have hpre : pull ⁻¹' G.siteArmEvent B T c =
      H.siteArmEvent (B.map e.toEquiv.toEmbedding) (T.map e.toEquiv.toEmbedding) (e c) := by
    ext σ
    exact (mem_siteArmEvent_map_iso e B T c σ).symm
  rw [← hmap, map_measureReal_apply hpull_meas (G.measurableSet_siteArmEvent B T c), hpre]

end SimpleGraph

end SiteArmEvents

section PlanarSiteArmDecay

namespace Combinatorics.Grid

open SimpleGraph ProbabilityTheory MeasureTheory Filter
open scoped Topology

/-- Planar square-grid one-arm event $\{c \to \partial_{\mathrm{int}} \Lambda_L(c)\}$ inside the
square box `gridInfBall c L` on `gridGraphZ2`. -/
def gridSiteArmEvent (c : ℤ × ℤ) (L : ℕ) : Set ((ℤ × ℤ) → Bool) :=
  gridGraphZ2.siteArmEvent (gridInfBall c L) (gridInfSphere c L) c

/-- Definitional expansion of `Combinatorics.Grid.gridSiteArmEvent`. -/
lemma gridSiteArmEvent_def (c : ℤ × ℤ) (L : ℕ) :
    gridSiteArmEvent c L = gridGraphZ2.siteArmEvent (gridInfBall c L) (gridInfSphere c L) c :=
  rfl

/-- `gridSiteArmEvent c L` is an upper event in the site configuration. -/
theorem isUpperSet_gridSiteArmEvent (c : ℤ × ℤ) (L : ℕ) :
    IsUpperSet (gridSiteArmEvent c L) :=
  gridGraphZ2.isUpperSet_siteArmEvent (gridInfBall c L) (gridInfSphere c L) c

/-- `gridSiteArmEvent c L` is measurable in the product $\sigma$-algebra on `(ℤ × ℤ) → Bool`. -/
theorem measurableSet_gridSiteArmEvent (c : ℤ × ℤ) (L : ℕ) :
    MeasurableSet (gridSiteArmEvent c L) :=
  gridGraphZ2.measurableSet_siteArmEvent (gridInfBall c L) (gridInfSphere c L) c

/-- At radius $L = 0$, `gridSiteArmEvent c 0` is the single-site open event $\{\sigma(c) = 1\}$. -/
@[simp]
theorem gridSiteArmEvent_zero (c : ℤ × ℤ) :
    gridSiteArmEvent c 0 = {σ : (ℤ × ℤ) → Bool | σ c = true} := by
  ext σ
  rw [gridSiteArmEvent_def, mem_siteArmEvent, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, _, w, hw⟩
    exact (hw c w.start_mem_support).2
  · intro hc
    refine ⟨c, by simp, Walk.nil, fun p hp ↦ ?_⟩
    rw [Walk.support_nil, List.mem_singleton] at hp
    rw [hp]
    exact ⟨self_mem_gridInfBall c 0, hc⟩

/-- Graph homomorphism embedding the planar square grid `gridGraphZ2` into the triangular lattice
`SimpleGraph.triangularLatticeGraph` via the identity on vertices. -/
def gridGraphZ2ToTriangularHom : gridGraphZ2 →g triangularLatticeGraph where
  toFun := id
  map_rel' := by
    intro u v hadj
    rw [gridGraphZ2_adj] at hadj
    rw [triangularLatticeGraph_adj, triangularDist_def, triangularNorm_def]
    dsimp only [id_eq, Prod.fst_sub, Prod.snd_sub]
    omega

/-- `gridGraphZ2ToTriangularHom` acts as the identity on lattice coordinates. -/
@[simp, grind =]
lemma gridGraphZ2ToTriangularHom_apply (u : ℤ × ℤ) : gridGraphZ2ToTriangularHom u = u := rfl

private lemma exists_prefix_walk_hexNorm_eq {c : ℤ × ℤ} {R : ℕ} :
    ∀ {u v : ℤ × ℤ} (w : triangularLatticeGraph.Walk u v),
      hexNorm (u - c) ≤ R → R ≤ hexNorm (v - c) →
        ∃ b : ℤ × ℤ, hexNorm (b - c) = R ∧
          ∃ w' : triangularLatticeGraph.Walk u b,
            ∀ p ∈ w'.support, p ∈ w.support ∧ hexNorm (p - c) ≤ R
  | u, _, .nil, hu, hv => ⟨u, le_antisymm hu hv, .nil, fun p hp ↦ by
      rw [Walk.support_nil, List.mem_singleton] at hp
      rw [hp]
      exact ⟨Walk.start_mem_support _, hu⟩⟩
  | u, _, .cons (v := x) hadj q, hu, hv => by
      by_cases huR : hexNorm (u - c) = R
      · exact ⟨u, huR, .nil, fun p hp ↦ by
          rw [Walk.support_nil, List.mem_singleton] at hp
          rw [hp]
          exact ⟨Walk.start_mem_support _, hu⟩⟩
      · have hx_le : hexNorm (x - c) ≤ R := by
          have hstep := hexNorm_sub_le_succ_of_adj c hadj
          omega
        obtain ⟨b, hb, q', hq'⟩ := exists_prefix_walk_hexNorm_eq q hx_le hv
        refine ⟨b, hb, .cons hadj q', fun p hp ↦ ?_⟩
        rw [Walk.support_cons] at hp ⊢
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨List.mem_cons_self, hu⟩
        · exact ⟨List.mem_cons_of_mem _ (hq' p hp').1, (hq' p hp').2⟩

/-- Whenever $4^K \le L$, any square-lattice open box arm from $c$ to $S^\infty_L(c)$ yields a
triangular-lattice open arm in `ProbabilityTheory.hexArmEvent c 0 (4 ^ K) true`. -/
theorem gridSiteArmEvent_subset_hexArmEvent (c : ℤ × ℤ) {K L : ℕ} (hKL : 4 ^ K ≤ L) :
    gridSiteArmEvent c L ⊆ hexArmEvent c 0 (4 ^ K) true := by
  intro σ hσ
  rw [gridSiteArmEvent_def, mem_siteArmEvent] at hσ
  obtain ⟨v, hv, w, hw⟩ := hσ
  rw [mem_gridInfSphere] at hv
  have hv_hex : L ≤ hexNorm (v - c) := by
    have hle := hexNorm_le_iff.mp (le_refl (hexNorm (v - c)))
    simp only [Prod.fst_sub, Prod.snd_sub] at hle
    omega
  have hc_hex0 : hexNorm (c - c) = 0 := by
    rw [sub_self]
    exact hexNorm_zero
  obtain ⟨b, hb, w', hw'⟩ := exists_prefix_walk_hexNorm_eq
    (w.map gridGraphZ2ToTriangularHom) (hc_hex0 ▸ Nat.zero_le _) (hKL.trans hv_hex)
  change σ ∈ walkEvent (hexBall c (4 ^ K)) (hexBall c 0) (hexSphere c (4 ^ K)) true
  rw [mem_walkEvent_iff]
  refine ⟨c, mem_hexBall_iff.mpr hc_hex0.le, b,
    mem_hexSphere_iff.mpr hb, w', fun p hp ↦ ?_⟩
  obtain ⟨hp_sup, hp_norm⟩ := hw' p hp
  rw [Walk.support_map, List.mem_map] at hp_sup
  obtain ⟨q, hq_sup, rfl⟩ := hp_sup
  exact ⟨mem_hexBall_iff.mpr hp_norm, (hw q hq_sup).2⟩

private lemma siteMeasure_half_real_eq_critProb (E : Set ((ℤ × ℤ) → Bool)) :
    (gridGraphZ2.siteMeasure ⟨(1 : ℝ) / 2, by norm_num⟩).real E = critProb E := by
  rw [SimpleGraph.siteMeasure_def]
  have hp : (⟨(1 : ℝ) / 2, by norm_num⟩ : unitInterval) = criticalTriangularSiteProb :=
    Subtype.ext criticalTriangularSiteProb_coe.symm
  rw [hp]
  rfl

/-- Exponential one-arm upper bound in $\log_4 L$ for subcritical and critical ($p \le 1/2$)
square-grid site percolation: for $4^K \le L$, the probability of an open path from $c$ to
$\partial_{\mathrm{int}} \Lambda_L(c)$ is at most $(1 - c_0)^K$. -/
theorem siteMeasure_real_gridSiteArmEvent_pow_le_of_le (c : ℤ × ℤ) {p : unitInterval}
    (hp : p ≤ ⟨(1 : ℝ) / 2, by norm_num⟩) {K L : ℕ} (hKL : 4 ^ K ≤ L) :
    (gridGraphZ2.siteMeasure p).real (gridSiteArmEvent c L) ≤
      (1 - annulusProbLB) ^ K := by
  calc
    (gridGraphZ2.siteMeasure p).real (gridSiteArmEvent c L)
      ≤ (gridGraphZ2.siteMeasure ⟨(1 : ℝ) / 2, by norm_num⟩).real (gridSiteArmEvent c L) := by
          rw [SimpleGraph.siteMeasure_def, SimpleGraph.siteMeasure_def]
          exact bernoulliHomMeasure_real_mono_of_isUpperSet hp
            (isUpperSet_gridSiteArmEvent c L) (measurableSet_gridSiteArmEvent c L)
    _ ≤ (gridGraphZ2.siteMeasure ⟨(1 : ℝ) / 2, by norm_num⟩).real (hexArmEvent c 0 (4 ^ K) true) :=
          measureReal_mono (gridSiteArmEvent_subset_hexArmEvent c hKL)
    _ = critProb (hexArmEvent c 0 (4 ^ K) true) := siteMeasure_half_real_eq_critProb _
    _ ≤ (1 - annulusProbLB) ^ K :=
          critProb_hexArmEvent_pow_le c (m₀ := 1) le_rfl (by omega) (by rw [mul_one]) true

/-- Exponential one-arm upper bound for critical ($p = 1/2$) square-grid site percolation: for
$4^K \le L$, the probability of an open path from $c$ to $\partial_{\mathrm{int}} \Lambda_L(c)$ is
at most $(1 - c_0)^K$. -/
theorem siteMeasure_real_gridSiteArmEvent_pow_le (c : ℤ × ℤ) {K L : ℕ} (hKL : 4 ^ K ≤ L) :
    (gridGraphZ2.siteMeasure ⟨(1 : ℝ) / 2, by norm_num⟩).real (gridSiteArmEvent c L) ≤
      (1 - annulusProbLB) ^ K :=
  siteMeasure_real_gridSiteArmEvent_pow_le_of_le c le_rfl hKL

/-- **Critical Planar Site One-Arm Decay** on `gridGraphZ2`: at $p = 1/2$, the probability that $c$
is connected by open sites inside $\Lambda_L(c)$ to $\partial_{\mathrm{int}} \Lambda_L(c)$ tends
to $0$ as $L \to \infty$. -/
theorem tendsto_siteMeasure_real_gridSiteArmEvent_zero (c : ℤ × ℤ) :
    Tendsto
      (fun L : ℕ ↦ (gridGraphZ2.siteMeasure ⟨(1 : ℝ) / 2, by norm_num⟩).real (gridSiteArmEvent c L))
      atTop (𝓝 0) := by
  have hlog : Tendsto (fun L : ℕ ↦ Nat.log 4 L) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦
      ⟨4 ^ b, fun n hn ↦ Nat.le_log_of_pow_le (by decide : 1 < 4) hn⟩
  have hpow : Tendsto (fun L : ℕ ↦ (1 - annulusProbLB) ^ Nat.log 4 L) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [annulusProbLB_lt_one])
      (by linarith [annulusProbLB_pos])).comp hlog
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with L hL
  exact siteMeasure_real_gridSiteArmEvent_pow_le c
    (Nat.pow_log_le_self 4 (Nat.pos_iff_ne_zero.mp hL))

/-- **Boundary evaluation ($L = 0$)**: the radius-$0$ arm probability equals $p$. -/
theorem siteMeasure_real_gridSiteArmEvent_zero (c : ℤ × ℤ) (p : unitInterval) :
    (gridGraphZ2.siteMeasure p).real (gridSiteArmEvent c 0) = (p : ℝ) := by
  rw [gridSiteArmEvent_zero, SimpleGraph.siteMeasure_def, bernoulliHomMeasure_def,
    bernoulliProdMeasure_real_eval_true]

/-- **Boundary evaluation ($p = 0$)**: at density $p = 0$, every box one-arm probability
vanishes. -/
theorem siteMeasure_real_gridSiteArmEvent_param_zero (c : ℤ × ℤ) (L : ℕ) :
    (gridGraphZ2.siteMeasure 0).real (gridSiteArmEvent c L) = 0 := by
  have hsub : gridSiteArmEvent c L ⊆ {σ : (ℤ × ℤ) → Bool | σ c = true} := by
    intro σ hσ
    obtain ⟨_, _, w, hw⟩ := (mem_siteArmEvent).mp hσ
    exact (hw c w.start_mem_support).2
  have hnull : gridGraphZ2.siteMeasure 0 {σ : (ℤ × ℤ) → Bool | σ c = true} = 0 := by
    rw [SimpleGraph.siteMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_eval_true]
    simp
  rw [measureReal_def, Measure.mono_null hsub hnull, ENNReal.toReal_zero]

/-- **Boundary evaluation ($p = 1$)**: at density $p = 1$, every box one-arm probability equals
$1$. -/
theorem siteMeasure_real_gridSiteArmEvent_param_one (c : ℤ × ℤ) (L : ℕ) :
    (gridGraphZ2.siteMeasure 1).real (gridSiteArmEvent c L) = 1 := by
  have hmem : (fun _ : ℤ × ℤ ↦ true) ∈ gridSiteArmEvent c L := by
    rw [gridSiteArmEvent_def, mem_siteArmEvent]
    have hL : c + ((L : ℤ), 0) ∈ gridInfSphere c L := by
      rw [mem_gridInfSphere, Prod.fst_add, Prod.snd_add]
      omega
    suffices hwalk : ∀ k : ℕ,
        ∃ w : gridGraphZ2.Walk c (c + ((k : ℤ), 0)),
          ∀ p ∈ w.support, p ∈ gridInfBall c k by
      obtain ⟨w, hw⟩ := hwalk L
      exact ⟨c + ((L : ℤ), 0), hL, w, fun p hp ↦ ⟨hw p hp, rfl⟩⟩
    intro k
    induction k with
    | zero =>
      refine ⟨Walk.nil.copy rfl (Prod.ext (by simp) (by simp)), fun p hp ↦ ?_⟩
      rw [Walk.support_copy, Walk.support_nil, List.mem_singleton] at hp
      rw [hp]
      exact self_mem_gridInfBall c 0
    | succ k ih =>
      obtain ⟨wk, hwk⟩ := ih
      have hadj : gridGraphZ2.Adj (c + ((k : ℤ), 0)) (c + (((k + 1 : ℕ) : ℤ), 0)) := by
        rw [gridGraphZ2_adj, Prod.fst_add, Prod.snd_add, Prod.fst_add, Prod.snd_add]
        push_cast
        omega
      refine ⟨wk.concat hadj, fun p hp ↦ ?_⟩
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hp
      rcases hp with hpk | rfl
      · have hmemk := hwk p hpk
        rw [mem_gridInfBall] at hmemk ⊢
        omega
      · rw [mem_gridInfBall, Prod.fst_add, Prod.snd_add]
        push_cast
        omega
  rw [SimpleGraph.siteMeasure_def, bernoulliHomMeasure_one, measureReal_def,
    Measure.dirac_apply' _ (measurableSet_gridSiteArmEvent c L), Set.indicator_of_mem hmem,
    Pi.one_apply, ENNReal.toReal_one]

/-- **Sharpness witness**: at $p = 1$, the box one-arm probability fails to vanish as
$L \to \infty$. -/
theorem not_tendsto_siteMeasure_real_gridSiteArmEvent_one (c : ℤ × ℤ) :
    ¬ Tendsto (fun L : ℕ ↦ (gridGraphZ2.siteMeasure 1).real (gridSiteArmEvent c L))
      atTop (𝓝 0) := by
  intro h
  have h1 : Tendsto (fun L : ℕ ↦ (gridGraphZ2.siteMeasure 1).real (gridSiteArmEvent c L))
      atTop (𝓝 1) := by
    simp_rw [siteMeasure_real_gridSiteArmEvent_param_one c]
    exact tendsto_const_nhds
  linarith [tendsto_nhds_unique h h1]

end Combinatorics.Grid

namespace SimpleGraph

open Combinatorics.Grid ProbabilityTheory MeasureTheory Filter
open scoped Topology

/-- Lattice one-arm event $\{c \to S^\infty_L(c) \text{ within } B^\infty_L(c)\}$ on
`SimpleGraph.intLatticeGraph d`. -/
def intLatticeArmEvent (d : ℕ) (c : Fin d → ℤ) (L : ℕ) : Set ((Fin d → ℤ) → Bool) :=
  (intLatticeGraph d).siteArmEvent (intLInfBall c L) (intLInfSphere c L) c

/-- Definitional expansion of `SimpleGraph.intLatticeArmEvent`. -/
lemma intLatticeArmEvent_def (d : ℕ) (c : Fin d → ℤ) (L : ℕ) :
    intLatticeArmEvent d c L =
      (intLatticeGraph d).siteArmEvent (intLInfBall c L) (intLInfSphere c L) c := rfl

/-- In dimension $d = 2$, `intLatticeArmEvent 2` has the exact same site-percolation probability as
`gridSiteArmEvent` under `gridGraphZ2IsoIntLatticeTwo`. -/
theorem siteMeasure_real_intLatticeArmEvent_two_eq (c : ℤ × ℤ) (L : ℕ) (p : unitInterval) :
    ((intLatticeGraph 2).siteMeasure p).real
        (intLatticeArmEvent 2 (gridGraphZ2IsoIntLatticeTwo c) L) =
      (gridGraphZ2.siteMeasure p).real (gridSiteArmEvent c L) := by
  rw [intLatticeArmEvent_def, ← map_gridGraphZ2IsoIntLatticeTwo_gridInfBall,
    ← map_gridGraphZ2IsoIntLatticeTwo_gridInfSphere]
  exact siteMeasure_real_siteArmEvent_map_iso gridGraphZ2IsoIntLatticeTwo
    (gridInfBall c L) (gridInfSphere c L) c p

/-- **Critical Planar Site One-Arm Decay** on `SimpleGraph.intLatticeGraph 2`: at $p = 1/2$, the
box one-arm probability vanishes as $L \to \infty$. -/
theorem tendsto_siteMeasure_real_intLatticeArmEvent_zero (c : Fin 2 → ℤ) :
    Tendsto
      (fun L : ℕ ↦ ((intLatticeGraph 2).siteMeasure ⟨(1 : ℝ) / 2, by norm_num⟩).real
        (intLatticeArmEvent 2 c L))
      atTop (𝓝 0) := by
  have hc : gridGraphZ2IsoIntLatticeTwo (gridGraphZ2IsoIntLatticeTwo.symm c) = c :=
    gridGraphZ2IsoIntLatticeTwo.apply_symm_apply c
  refine (tendsto_siteMeasure_real_gridSiteArmEvent_zero (gridGraphZ2IsoIntLatticeTwo.symm c)).congr
    fun L ↦ ?_
  rw [← siteMeasure_real_intLatticeArmEvent_two_eq (gridGraphZ2IsoIntLatticeTwo.symm c) L, hc]

end SimpleGraph

end PlanarSiteArmDecay
