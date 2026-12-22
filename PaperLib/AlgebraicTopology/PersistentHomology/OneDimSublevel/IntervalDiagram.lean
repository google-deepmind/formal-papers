module

public import PaperLib.AlgebraicTopology.PersistentHomology.OneDimSublevel.GridStability
public import PaperLib.AlgebraicTopology.PersistentHomology.OneDimSublevel.Limit
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Continuous Interval Sublevel Persistence Diagrams

This module constructs the zero-dimensional sublevel persistence diagram
`AlgebraicTopology.sublevelDiagram` of a continuous function on a compact real interval as the
bottleneck Cauchy limit of its $2^k$-dyadic grid diagrams, establishing $L^\infty$ bottleneck
stability, diagonal shift equivariance, exact evaluation on piecewise-monotone maps, monotone
reparametrization invariance, concatenation additivity at a shared global maximum, global extremum
support containment, and right-endpoint restriction along a monotone tail under standard Lean
axioms.

## Main declarations

- `AlgebraicTopology.LocallyFiniteDiagram.shiftDiag`
- `AlgebraicTopology.IsBottleneckMatched.shiftDiag`
- `AlgebraicTopology.dyadicVec`, `AlgebraicTopology.sublevelDiagram`
- `AlgebraicTopology.exists_tendsto_dyadic_sublevelDiagram`,
  `AlgebraicTopology.sublevelDiagram_eq_of_tendsto_dyadic`
- `AlgebraicTopology.isBottleneckMatched_sublevelDiagram`,
  `AlgebraicTopology.sublevelDiagram_add_const`
- `AlgebraicTopology.sublevelDiagram_eq_gridDiagram_of_piecewiseMonotone`,
  `AlgebraicTopology.sublevelDiagram_comp_monotoneOn`,
  `AlgebraicTopology.sublevelDiagram_concat_at_max`,
  `AlgebraicTopology.supp_sublevelDiagram_subset_Icc`,
  `AlgebraicTopology.min_max_mem_supp_sublevelDiagram`,
  `AlgebraicTopology.sublevelDiagram_restrict_right_of_monotoneOn`

## References

* Thomas Bonis, Frédéric Chazal, Bertrand Michel, Wojciech Reise, *Topological phase estimation
  method for reparameterized periodic functions*, arXiv:2205.14390 (2022) (source licensed under
  CC BY 4.0).
-/

public section

namespace AlgebraicTopology
/-! ### Diagonal shift and bottleneck limit helpers -/

namespace LocallyFiniteDiagram

/-- Diagonal translation of a persistence diagram by $(c, c)$, sending $(b, d)$ to
$(b + c, d + c)$. -/
def shiftDiag (c : ℝ) (D : LocallyFiniteDiagram) : LocallyFiniteDiagram where
  mult p := D.mult (p.1 - c, p.2 - c)
  lt_of_mult_pos p hp := by linarith [D.lt_of_mult_pos (p.1 - c, p.2 - c) hp]
  finite_pers_gt ε hε :=
    ((D.finite_pers_gt ε hε).image fun q : ℝ × ℝ ↦ (q.1 + c, q.2 + c)).subset fun p ⟨hp, hpos⟩ ↦
      ⟨(p.1 - c, p.2 - c), ⟨by dsimp; linarith, hpos⟩, by ext <;> dsimp <;> ring⟩

/-- Multiplicity of `D.shiftDiag c` at $p$ equals `D.mult (p.1 - c, p.2 - c)`. -/
@[simp, grind =]
lemma shiftDiag_mult (c : ℝ) (D : LocallyFiniteDiagram) (p : ℝ × ℝ) :
    (D.shiftDiag c).mult p = D.mult (p.1 - c, p.2 - c) := by rfl

/-- Shifting a diagram by $0$ acts as the identity. -/
@[simp]
lemma shiftDiag_zero (D : LocallyFiniteDiagram) : D.shiftDiag 0 = D := by ext p; simp

/-- Shifting the zero diagram produces the zero diagram. -/
@[simp]
lemma zero_shiftDiag (c : ℝ) : (0 : LocallyFiniteDiagram).shiftDiag c = 0 := by ext p; simp

/-- `shiftDiag c` distributes over addition of persistence diagrams. -/
@[simp]
lemma add_shiftDiag (c : ℝ) (D₁ D₂ : LocallyFiniteDiagram) :
    (D₁ + D₂).shiftDiag c = D₁.shiftDiag c + D₂.shiftDiag c := by ext p; rfl

/-- Support membership characterization for `D.shiftDiag c`. -/
@[grind =]
lemma mem_supp_shiftDiag_iff {c : ℝ} {D : LocallyFiniteDiagram} {p : ℝ × ℝ} :
    p ∈ (D.shiftDiag c).supp ↔ (p.1 - c, p.2 - c) ∈ D.supp := Iff.rfl

end LocallyFiniteDiagram

private def pEquivCongr {α₁ β₁ α₂ β₂ : Type*} (e₁ : α₁ ≃ α₂) (e₂ : β₁ ≃ β₂)
    (m : α₂ ≃. β₂) : α₁ ≃. β₁ where
  toFun i := (m (e₁ i)).map e₂.symm; invFun j := (m.symm (e₂ j)).map e₁.symm
  inv i j := by
    simp only [Option.map_eq_some_iff]
    exact ⟨fun ⟨x, hx, hi⟩ ↦ ⟨e₂ j, m.eq_some_iff.mp (by rw [← hi, e₁.apply_symm_apply]; exact hx),
        e₂.symm_apply_apply j⟩,
      fun ⟨y, hy, hj⟩ ↦ ⟨e₁ i, m.eq_some_iff.mpr (by rw [← hj, e₂.apply_symm_apply]; exact hy),
        e₁.symm_apply_apply i⟩⟩

/-- Diagonal translation preserves `IsBottleneckMatched` with the same threshold $\delta$. -/
lemma IsBottleneckMatched.shiftDiag {D₁ D₂ : LocallyFiniteDiagram} {δ : ℝ} (c : ℝ)
    (h : IsBottleneckMatched D₁ D₂ δ) :
    IsBottleneckMatched (D₁.shiftDiag c) (D₂.shiftDiag c) δ := by
  rcases h with ⟨hδ, m, hpair, hleft, hright⟩
  let slotShift (D : LocallyFiniteDiagram) : (D.shiftDiag c).Slot ≃ D.Slot :=
    Equiv.sigmaCongr (Equiv.addRight (-c, -c)) fun p ↦ finCongr (by
      change D.mult (p.1 - c, p.2 - c) = D.mult (p.1 + -c, p.2 + -c)
      rw [show (p.1 - c, p.2 - c) = (p.1 + -c, p.2 + -c) from Prod.ext (by ring) (by ring)])
  have hdP : ∀ p q : ℝ × ℝ, dist p q = dist (p.1 + -c, p.2 + -c) (q.1 + -c, q.2 + -c) :=
    fun p q ↦ by simp only [Prod.dist_eq, Real.dist_eq]; congr 1 <;> congr 1 <;> ring
  have hdD : ∀ p : ℝ × ℝ, dist p (diagonalProj p) =
      dist (p.1 + -c, p.2 + -c) (diagonalProj (p.1 + -c, p.2 + -c)) := fun p ↦ by
    simp only [diagonalProj_def, Prod.dist_eq, Real.dist_eq]; congr 1 <;> congr 1 <;> ring
  let e₁ := slotShift D₁; let e₂ := slotShift D₂
  refine ⟨hδ, pEquivCongr e₁ e₂ m, fun i j hij ↦ ?_, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · obtain ⟨y, hy, hj_eq⟩ := Option.map_eq_some_iff.mp hij
    rw [show y = e₂ j by rw [← hj_eq, e₂.apply_symm_apply]] at hy
    exact hdP i.1 j.1 ▸ hpair (e₁ i) (e₂ j) hy
  · exact hdD i.1 ▸ hleft (e₁ i) (Option.map_eq_none_iff.mp hi)
  · exact hdD j.1 ▸ hright (e₂ j) (Option.map_eq_none_iff.mp hj)

private def slotAddEquiv (D₁ D₂ : LocallyFiniteDiagram) : (D₁ + D₂).Slot ≃ D₁.Slot ⊕ D₂.Slot :=
  (Equiv.sigmaCongrRight fun p ↦
    (finCongr (LocallyFiniteDiagram.add_mult D₁ D₂ p)).trans finSumFinEquiv.symm).trans
    (Equiv.sigmaSumDistrib _ _)

private lemma IsBottleneckMatched.add_max {D₁ D₁' D₂ D₂' : LocallyFiniteDiagram} {δ₁ δ₂ : ℝ}
    (h₁ : IsBottleneckMatched D₁ D₁' δ₁) (h₂ : IsBottleneckMatched D₂ D₂' δ₂) :
    IsBottleneckMatched (D₁ + D₂) (D₁' + D₂') (max δ₁ δ₂) := by
  rcases h₁ with ⟨hδ₁, m₁, hp₁, hl₁, hr₁⟩; rcases h₂ with ⟨_, m₂, hp₂, hl₂, hr₂⟩
  let eL := slotAddEquiv D₁ D₂; let eR := slotAddEquiv D₁' D₂'
  let mSum : D₁.Slot ⊕ D₂.Slot ≃. D₁'.Slot ⊕ D₂'.Slot :=
    { toFun := Sum.elim (fun a ↦ (m₁ a).map Sum.inl) (fun a ↦ (m₂ a).map Sum.inr)
      invFun := Sum.elim (fun b ↦ (m₁.symm b).map Sum.inl) (fun b ↦ (m₂.symm b).map Sum.inr)
      inv := fun x y ↦ by rcases x <;> rcases y <;> simp [m₁.eq_some_iff, m₂.eq_some_iff] }
  refine ⟨hδ₁.trans (le_max_left _ _), pEquivCongr eL eR mSum, fun i j hij ↦ ?_,
    fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · obtain ⟨i', rfl⟩ := eL.symm.surjective i; obtain ⟨j', rfl⟩ := eR.symm.surjective j
    obtain ⟨y, hy, hy_eq⟩ := Option.map_eq_some_iff.mp hij
    rw [eL.apply_symm_apply] at hy
    rcases eR.symm.injective hy_eq with rfl
    rcases i' with a₁ | a₂ <;> rcases y with b₁ | b₂
    · obtain ⟨b₁', hb₁', heq⟩ := Option.map_eq_some_iff.mp hy
      rcases Sum.inl.inj heq with rfl; exact (hp₁ a₁ b₁' hb₁').trans (le_max_left _ _)
    · simp [mSum] at hy
    · simp [mSum] at hy
    · obtain ⟨b₂', hb₂', heq⟩ := Option.map_eq_some_iff.mp hy
      rcases Sum.inr.inj heq with rfl; exact (hp₂ a₂ b₂' hb₂').trans (le_max_right _ _)
  · obtain ⟨i', rfl⟩ := eL.symm.surjective i
    have hi' := Option.map_eq_none_iff.mp hi; rw [eL.apply_symm_apply] at hi'
    rcases i' with a₁ | a₂
    · exact (hl₁ a₁ (Option.map_eq_none_iff.mp hi')).trans (le_max_left _ _)
    · exact (hl₂ a₂ (Option.map_eq_none_iff.mp hi')).trans (le_max_right _ _)
  · obtain ⟨j', rfl⟩ := eR.symm.surjective j
    have hj' := Option.map_eq_none_iff.mp hj; rw [eR.apply_symm_apply] at hj'
    rcases j' with b₁ | b₂
    · exact (hr₁ b₁ (Option.map_eq_none_iff.mp hj')).trans (le_max_left _ _)
    · exact (hr₂ b₂ (Option.map_eq_none_iff.mp hj')).trans (le_max_right _ _)

private lemma supp_subset_Icc_of_tendsto_matched {Dseq : ℕ → LocallyFiniteDiagram}
    {D : LocallyFiniteDiagram} {δ : ℕ → ℝ} {m M : ℝ}
    (hδ : Filter.Tendsto δ Filter.atTop (nhds 0)) (hm : ∀ k, IsBottleneckMatched (Dseq k) D (δ k))
    (hbnd : ∀ k p, p ∈ (Dseq k).supp → m ≤ p.1 ∧ p.2 ≤ M) {p : ℝ × ℝ} (hp : p ∈ D.supp) :
    m ≤ p.1 ∧ p.2 ≤ M := by
  have hlt : p.1 < p.2 := D.lt_of_mem_supp hp
  have hb : ∀ ε > 0, m - ε ≤ p.1 ∧ p.2 ≤ M + ε := fun ε hε ↦ by
    obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp
      ((tendsto_order.mp hδ).2 (min ε ((p.2 - p.1) / 2)) (lt_min hε (by linarith)))
    rcases hm k with ⟨_, mK, hpK, _, hrK⟩; let j : D.Slot := ⟨p, ⟨0, hp⟩⟩
    rcases hmj : mK.symm j with _ | i
    · have hd := hrK j hmj; change dist p (diagonalProj p) ≤ δ k at hd
      rw [dist_diagonalProj, abs_of_pos (sub_pos.mpr hlt)] at hd
      linarith [hk k le_rfl, min_le_right ε ((p.2 - p.1) / 2)]
    · have hd := hpK i j (mK.eq_some_iff.mp hmj)
      have hqi := hbnd k ((Dseq k).point i) ((Dseq k).point_mem_supp i)
      change dist ((Dseq k).point i) p ≤ δ k at hd
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hd
      have h1 := abs_le.mp ((le_max_left _ _).trans hd)
      have h2 := abs_le.mp ((le_max_right _ _).trans hd)
      have hkε := (hk k le_rfl).trans_le (min_le_left _ _)
      exact ⟨by linarith [hqi.1], by linarith [hqi.2]⟩
  exact ⟨by by_contra h; linarith [(hb ((m - p.1) / 2) (by linarith)).1],
    by by_contra h; linarith [(hb ((p.2 - M) / 2) (by linarith)).2]⟩

private lemma mem_supp_of_tendsto_matched
    {Dseq : ℕ → LocallyFiniteDiagram} {D : LocallyFiniteDiagram}
    {δ : ℕ → ℝ} {p : ℝ × ℝ} (hlt : p.1 < p.2) (hδ : Filter.Tendsto δ Filter.atTop (nhds 0))
    (hm : ∀ k, IsBottleneckMatched (Dseq k) D (δ k)) (hmem : ∀ k, p ∈ (Dseq k).supp) :
    p ∈ D.supp := by
  classical
  by_contra hp_not
  let η := (p.2 - p.1) / 4; have hη : 0 < η := by dsimp [η]; linarith
  have hfin := D.finite_supp_pers_gt (2 * η) (by linarith)
  let R : Finset ℝ := insert η (hfin.toFinset.image (dist p))
  have hR_ne : R.Nonempty := Finset.insert_nonempty _ _
  let ρ : ℝ := R.min' hR_ne
  have hρ_pos : 0 < ρ := (Finset.lt_min'_iff R hR_ne).mpr fun r hr ↦ by
    rcases Finset.mem_insert.mp hr with rfl | hrS
    · exact hη
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hrS
      exact dist_pos.mpr fun heq ↦ hp_not (heq ▸ (hfin.mem_toFinset.mp hq).1)
  have hρ_le : ρ ≤ η := Finset.min'_le R η (Finset.mem_insert_self η _)
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hδ).2 ρ hρ_pos)
  rcases hm k with ⟨_, mK, hpK, hlK, _⟩; let i : (Dseq k).Slot := ⟨p, ⟨0, hmem k⟩⟩
  rcases hmi : mK i with _ | j
  · have hd := hlK i hmi; change dist p (diagonalProj p) ≤ δ k at hd
    rw [dist_diagonalProj, abs_of_pos (sub_pos.mpr hlt)] at hd
    dsimp [η] at hρ_le; linarith [hk k le_rfl]
  · have hd0 : dist p (D.point j) ≤ δ k := hpK i j hmi
    have hd := hd0.trans_lt ((hk k le_rfl).trans_le hρ_le)
    have hq_S : D.point j ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨D.point_mem_supp j, by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hd
      have h1 := abs_lt.mp ((le_max_left _ _).trans_lt hd)
      have h2 := abs_lt.mp ((le_max_right _ _).trans_lt hd)
      dsimp [η] at h1 h2 ⊢; linarith⟩
    have hge : ρ ≤ dist p (D.point j) :=
      Finset.min'_le R _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hq_S))
    linarith [hk k le_rfl]

/-! ### Finite tuple helper and piecewise-linear interpolation -/

private def snocReal {m : ℕ} (v : Fin (m + 1) → ℝ) (val : ℝ) : Fin (m + 2) → ℝ :=
  fun i ↦ if h : i.val < m + 1 then v ⟨i.val, h⟩ else val

@[simp]
private lemma snocReal_castSucc {m : ℕ} (v : Fin (m + 1) → ℝ) (val : ℝ) (i : Fin (m + 1)) :
    snocReal v val i.castSucc = v i := by
  dsimp [snocReal]; exact dite_eq_left_iff.mpr fun hn ↦ (hn i.isLt).elim

@[simp]
private lemma snocReal_zero {m : ℕ} (v : Fin (m + 1) → ℝ) (val : ℝ) :
    snocReal v val 0 = v 0 := snocReal_castSucc v val 0

@[simp]
private lemma snocReal_last {m : ℕ} (v : Fin (m + 1) → ℝ) (val : ℝ) :
    snocReal v val (Fin.last (m + 1)) = val := by
  dsimp [snocReal, Fin.last]; exact dite_eq_right_iff.mpr fun h ↦ (Nat.lt_irrefl _ h).elim

private lemma monotone_snocReal {m : ℕ} {v : Fin (m + 1) → ℝ} {val : ℝ}
    (hv : Monotone v) (hlast : v (Fin.last m) ≤ val) : Monotone (snocReal v val) := fun i j hij ↦ by
  by_cases hj : j = Fin.last (m + 1)
  · subst hj; rw [snocReal_last]; by_cases hi : i = Fin.last (m + 1)
    · subst hi; rw [snocReal_last]
    · obtain ⟨qi, rfl⟩ := Fin.eq_castSucc_of_ne_last hi
      rw [snocReal_castSucc]; exact (hv (Fin.le_last qi)).trans hlast
  · obtain ⟨qj, rfl⟩ := Fin.eq_castSucc_of_ne_last hj
    obtain ⟨qi, rfl⟩ := Fin.eq_castSucc_of_ne_last fun h ↦
      absurd (h ▸ hij) (not_le_of_gt (Fin.castSucc_lt_last qj))
    rw [snocReal_castSucc, snocReal_castSucc]; exact hv (Fin.castSucc_le_castSucc_iff.mp hij)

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

private lemma plInterp_affine_val :
    ∀ {n : ℕ} (z v w : Fin (n + 1) → ℝ) (t x : ℝ),
      plInterp z (fun i ↦ (1 - t) * v i + t * w i) x =
        (1 - t) * plInterp z v x + t * plInterp z w x
  | 0, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, t, x => by
    dsimp [plInterp]; split_ifs
    · exact plInterp_affine_val _ _ _ t x
    · ring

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

private lemma gridDiagram_refine_real {n m : ℕ} {a b : ℝ} {z : Fin (n + 1) → ℝ}
    {u : Fin (m + 1) → ℝ} (f : ℝ → ℝ) (hz0 : z 0 = a) (hzn : z (Fin.last n) = b)
    (hz_mono : Monotone z) (hu0 : u 0 = a) (hum : u (Fin.last m) = b) (hu_strict : StrictMono u)
    (hsub : ∀ j : Fin (n + 1), ∃ p : Fin (m + 1), u p = z j) (hf_seg : ∀ j : Fin n,
      MonotoneOn f (Set.Icc (z j.castSucc) (z j.succ)) ∨
        AntitoneOn f (Set.Icc (z j.castSucc) (z j.succ))) :
    gridDiagram (f ∘ u) = gridDiagram (f ∘ z) := by
  classical
  choose φ hφ using hsub
  refine gridDiagram_refine_eq (hu_strict.injective (by rw [hφ 0, hz0, hu0]))
    (hu_strict.injective (by rw [hφ (Fin.last n), hzn, hum]))
    (fun i j hij ↦ hu_strict.le_iff_le.mp (by rw [hφ i, hφ j]; exact hz_mono hij))
    (fun j ↦ by simp [hφ j]) fun j ↦ ?_
  have hmem : ∀ {p}, φ j.castSucc ≤ p → p ≤ φ j.succ → u p ∈ Set.Icc (z j.castSucc) (z j.succ) :=
    fun h1 h2 ↦ ⟨hφ j.castSucc ▸ hu_strict.monotone h1, hφ j.succ ▸ hu_strict.monotone h2⟩
  rcases hf_seg j with hinc | hdec
  · exact Or.inl fun p q hp hpq hq ↦ hinc (hmem hp (hpq.trans hq)) (hmem (hp.trans hpq) hq)
      (hu_strict.monotone hpq)
  · exact Or.inr fun p q hp hpq hq ↦ hdec (hmem hp (hpq.trans hq)) (hmem (hp.trans hpq) hq)
      (hu_strict.monotone hpq)

/-! ### Continuous interval sublevel persistence diagram -/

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

/-- Uniform $2^k$-dyadic sample tuple of $f : \mathbb{R} \to \mathbb{R}$ on $[a, b]$. -/
noncomputable def dyadicVec (a b : ℝ) (f : ℝ → ℝ) (k : ℕ) : Fin (2 ^ k + 1) → ℝ :=
  fun i ↦ f (a + (b - a) * (i.val : ℝ) / (2 ^ k : ℝ))

/-- Unapplied definitional unfolding of `dyadicVec`. -/
lemma dyadicVec_def (a b : ℝ) (f : ℝ → ℝ) (k : ℕ) :
    dyadicVec a b f k = fun i ↦ f (a + (b - a) * (i.val : ℝ) / (2 ^ k : ℝ)) := by rfl

/-- Pointwise evaluation of `dyadicVec`. -/
@[simp, grind =]
lemma dyadicVec_apply (a b : ℝ) (f : ℝ → ℝ) (k : ℕ) (i : Fin (2 ^ k + 1)) :
    dyadicVec a b f k i = f (a + (b - a) * (i.val : ℝ) / (2 ^ k : ℝ)) := by rfl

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
  refine plInterp_dist_le_of_seg (strictMono_dyadicPt hab k) j hj
    (abs_sub_le_modulusSeq hf (dyadicPt_mem_Icc hab.le k j.castSucc) hx ?_)
    (abs_sub_le_modulusSeq hf (dyadicPt_mem_Icc hab.le k j.succ) hx ?_) <;>
  · rw [abs_le]; constructor <;> linarith [hj.1, hj.2, hstep]

private lemma isBottleneckMatched_dyadicVec_cauchy {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) {k m : ℕ} (hkm : k ≤ m) :
    IsBottleneckMatched (gridDiagram (dyadicVec a b f k))
      (gridDiagram (dyadicVec a b f m)) (modulusSeq a b f k) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hc : ∀ n, dyadicVec a a f n = fun _ ↦ f a := fun n ↦ by ext i; simp [dyadicVec]
    rw [hc k, hc m, gridDiagram_of_const, gridDiagram_of_const]
    exact (IsBottleneckMatched.refl 0).mono (modulusSeq_nonneg le_rfl hf k)
  · let fk := plInterp (dyadicPt a b k) (dyadicVec a b f k)
    have hfk_eq : fk ∘ dyadicPt a b k = dyadicVec a b f k := by
      ext i; exact plInterp_apply_vertex (strictMono_dyadicPt hlt k) i
    have href : gridDiagram (fk ∘ dyadicPt a b m) = gridDiagram (dyadicVec a b f k) := by
      rw [← hfk_eq]; refine gridDiagram_refine_real fk (dyadicPt_zero a b k) (dyadicPt_last a b k)
        (strictMono_dyadicPt hlt k).monotone (dyadicPt_zero a b m) (dyadicPt_last a b m)
        (strictMono_dyadicPt hlt m) (fun i ↦ ⟨⟨i.val * 2 ^ (m - k), ?_⟩, ?_⟩)
        (plInterp_seg_monotone_or_antitone (strictMono_dyadicPt hlt k))
      · have : i.val * 2 ^ (m - k) ≤ 2 ^ m :=
          (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ i.isLt)).trans_eq
            (by rw [← Nat.pow_add, Nat.add_sub_of_le hkm])
        omega
      · dsimp [dyadicPt]
        have hpow : (2 : ℝ) ^ m = (2 : ℝ) ^ k * (2 : ℝ) ^ (m - k) := by
          rw [← pow_add, Nat.add_sub_of_le hkm]
        have hne1 : (2 : ℝ) ^ k ≠ 0 := by positivity
        have hne2 : (2 : ℝ) ^ (m - k) ≠ 0 := by positivity
        push_cast; rw [hpow]; field_simp [hne1, hne2]
    rw [← href]; exact isBottleneckMatched_gridDiagram (modulusSeq_nonneg hab hf k) fun j ↦
      plInterp_dyadic_sub_le hlt hf k (dyadicPt_mem_Icc hab m j)

/-- Continuous zero-dimensional sublevel persistence diagram of $f : \mathbb{R} \to \mathbb{R}$ on
$[a, b]$, defined as the bottleneck Cauchy limit of its $2^k$-dyadic grid diagrams when $a \le b$
and $f$ is continuous on $[a, b]$, and $0$ otherwise. -/
noncomputable def sublevelDiagram (a b : ℝ) (f : ℝ → ℝ) : LocallyFiniteDiagram := by
  classical
  exact if h : a ≤ b ∧ ContinuousOn f (Set.Icc a b) then
    Classical.choose (exists_limit_of_cauchy (fun k ↦ gridDiagram (dyadicVec a b f k))
      (modulusSeq_nonneg h.1 h.2) (tendsto_modulusSeq h.1 h.2)
      (fun _ _ hkm ↦ isBottleneckMatched_dyadicVec_cauchy h.1 h.2 hkm))
  else 0

private lemma isBottleneckMatched_dyadicVec_sublevelDiagram {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) (k : ℕ) :
    IsBottleneckMatched (gridDiagram (dyadicVec a b f k)) (sublevelDiagram a b f)
      (modulusSeq a b f k) := by
  classical
  have h : a ≤ b ∧ ContinuousOn f (Set.Icc a b) := ⟨hab, hf⟩
  have hdef : sublevelDiagram a b f = Classical.choose
      (exists_limit_of_cauchy (fun n ↦ gridDiagram (dyadicVec a b f n))
        (modulusSeq_nonneg h.1 h.2) (tendsto_modulusSeq h.1 h.2)
        (fun _ _ hkm ↦ isBottleneckMatched_dyadicVec_cauchy h.1 h.2 hkm)) := by
    simp [sublevelDiagram, h]
  rw [hdef]; exact Classical.choose_spec (exists_limit_of_cauchy
    (fun n ↦ gridDiagram (dyadicVec a b f n))
    (modulusSeq_nonneg h.1 h.2) (tendsto_modulusSeq h.1 h.2)
    (fun _ _ hkm ↦ isBottleneckMatched_dyadicVec_cauchy h.1 h.2 hkm)) k

/-- Uniform convergence in bottleneck distance of the $2^k$-dyadic grid diagrams to
`sublevelDiagram a b f`. -/
theorem exists_tendsto_dyadic_sublevelDiagram {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    ∃ δ : ℕ → ℝ, (∀ k, 0 ≤ δ k) ∧ Filter.Tendsto δ Filter.atTop (nhds 0) ∧
      ∀ k, IsBottleneckMatched (gridDiagram (dyadicVec a b f k)) (sublevelDiagram a b f) (δ k) :=
  ⟨modulusSeq a b f, modulusSeq_nonneg hab hf, tendsto_modulusSeq hab hf,
    isBottleneckMatched_dyadicVec_sublevelDiagram hab hf⟩

/-- Any diagram $D$ matched to the $2^k$-dyadic grid diagrams of $f$ within $\varepsilon_k \to 0$
equals `sublevelDiagram a b f`. -/
theorem sublevelDiagram_eq_of_tendsto_dyadic {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) {D : LocallyFiniteDiagram} {ε : ℕ → ℝ}
    (hε : Filter.Tendsto ε Filter.atTop (nhds 0))
    (hm : ∀ k, IsBottleneckMatched (gridDiagram (dyadicVec a b f k)) D (ε k)) :
    sublevelDiagram a b f = D :=
  eq_of_isBottleneckMatched_zero (isBottleneckMatched_of_tendsto_seq _ _ le_rfl
    (by simpa using (tendsto_modulusSeq hab hf).add hε) fun k ↦
      (isBottleneckMatched_dyadicVec_sublevelDiagram hab hf k).symm.trans (hm k))

/-- Outside continuity on $[a, b]$, `sublevelDiagram a b f` defaults to $0$. -/
theorem sublevelDiagram_of_not_continuousOn {a b : ℝ} {f : ℝ → ℝ}
    (h : ¬ ContinuousOn f (Set.Icc a b)) : sublevelDiagram a b f = 0 := by simp [sublevelDiagram, h]

/-- On a degenerate or reversed interval $b \le a$, `sublevelDiagram a b f` vanishes. -/
theorem sublevelDiagram_of_le {a b : ℝ} (hab : b ≤ a) (f : ℝ → ℝ) :
    sublevelDiagram a b f = 0 := by
  rcases lt_or_eq_of_le hab with hlt | rfl
  · simp [sublevelDiagram, not_le.mpr hlt]
  · refine sublevelDiagram_eq_of_tendsto_dyadic le_rfl
      (by rw [Set.Icc_self]; exact continuousOn_singleton f b) tendsto_const_nhds fun k ↦ ?_
    rw [show dyadicVec b b f k = fun _ ↦ f b by ext i; simp [dyadicVec], gridDiagram_of_const]
    exact IsBottleneckMatched.refl 0

/-- At a single point $[a, a]$, `sublevelDiagram a a f = 0`. -/
@[simp]
theorem sublevelDiagram_self (a : ℝ) (f : ℝ → ℝ) : sublevelDiagram a a f = 0 :=
  sublevelDiagram_of_le le_rfl f

/-- The sublevel persistence diagram of a constant function is $0$. -/
@[simp]
theorem sublevelDiagram_const (a b c : ℝ) : sublevelDiagram a b (fun _ ↦ c) = 0 := by
  by_cases hab : a ≤ b
  · refine sublevelDiagram_eq_of_tendsto_dyadic hab continuousOn_const tendsto_const_nhds fun k ↦ ?_
    rw [show dyadicVec a b (fun _ ↦ c) k = fun _ ↦ c from rfl, gridDiagram_of_const]
    exact IsBottleneckMatched.refl 0
  · exact sublevelDiagram_of_le (le_of_not_ge hab) _

/-- `sublevelDiagram a b f` depends only on the restriction of $f$ to $[a, b]$. -/
theorem sublevelDiagram_congr {a b : ℝ} {f g : ℝ → ℝ} (hfg : Set.EqOn f g (Set.Icc a b)) :
    sublevelDiagram a b f = sublevelDiagram a b g := by
  by_cases hab : a ≤ b
  · by_cases hf : ContinuousOn f (Set.Icc a b)
    · have hg := hf.congr hfg.symm
      refine sublevelDiagram_eq_of_tendsto_dyadic hab hf (tendsto_modulusSeq hab hg) fun k ↦ ?_
      rw [show dyadicVec a b f k = dyadicVec a b g k by ext i; exact hfg (dyadicPt_mem_Icc hab k i)]
      exact isBottleneckMatched_dyadicVec_sublevelDiagram hab hg k
    · rw [sublevelDiagram_of_not_continuousOn hf,
        sublevelDiagram_of_not_continuousOn fun hg' ↦ hf (hg'.congr hfg)]
  · rw [sublevelDiagram_of_le (le_of_not_ge hab), sublevelDiagram_of_le (le_of_not_ge hab)]

/-- **$L^\infty$ bottleneck stability of `sublevelDiagram`**. -/
theorem isBottleneckMatched_sublevelDiagram {a b : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hfg : ∀ x ∈ Set.Icc a b, |f x - g x| ≤ δ) :
    IsBottleneckMatched (sublevelDiagram a b f) (sublevelDiagram a b g) δ :=
  isBottleneckMatched_of_tendsto_seq _ _ hδ
    (by
      simpa using ((tendsto_modulusSeq hab hf).add tendsto_const_nhds).add
        (tendsto_modulusSeq hab hg))
    fun k ↦ ((isBottleneckMatched_dyadicVec_sublevelDiagram hab hf k).symm.trans
      (isBottleneckMatched_gridDiagram hδ fun i ↦ hfg _ (dyadicPt_mem_Icc hab k i))).trans
      (isBottleneckMatched_dyadicVec_sublevelDiagram hab hg k)

private lemma diagramOfPairs_add_const {m : ℕ} (v : Fin (m + 1) → ℝ) (c : ℝ) :
    ∀ pairs : List (Fin (m + 1) × Fin (m + 1)),
      diagramOfPairs (fun i ↦ v i + c) pairs = (diagramOfPairs v pairs).shiftDiag c
  | [] => by simp [diagramOfPairs_nil]
  | p :: ps => by
    rw [diagramOfPairs_cons, diagramOfPairs_cons, LocallyFiniteDiagram.add_shiftDiag,
      diagramOfPairs_add_const v c ps]
    congr 1; split_ifs with h1 h2
    · ext q
      simp only [LocallyFiniteDiagram.single_mult, LocallyFiniteDiagram.shiftDiag_mult,
        Prod.ext_iff]
      split_ifs with hq1 hq2 hq2 <;> first | rfl |
        exact (hq2 ⟨by linarith [hq1.1], by linarith [hq1.2]⟩).elim |
        exact (hq1 ⟨by linarith [hq2.1], by linarith [hq2.2]⟩).elim
    · linarith
    · linarith
    · exact (LocallyFiniteDiagram.zero_shiftDiag c).symm

private lemma gridDiagram_add_const {m : ℕ} (v : Fin (m + 1) → ℝ) (c : ℝ) :
    gridDiagram (fun i ↦ v i + c) = (gridDiagram v).shiftDiag c := by
  let σ := Tuple.sort v
  rw [← gridDiagramWithPerm_eq_of_monotone (σ := σ) (fun a b hab ↦ by
      have h := Tuple.monotone_sort v hab; dsimp at h ⊢; linarith),
    gridDiagram_def, gridDiagramWithPerm_eq_diagramOfPairs, gridDiagramWithPerm_eq_diagramOfPairs,
    diagramOfPairs_add_const]

/-- Adding a constant $c$ to $f$ shifts `sublevelDiagram a b f` diagonally by $(c, c)$. -/
theorem sublevelDiagram_add_const (a b : ℝ) (f : ℝ → ℝ) (c : ℝ) :
    sublevelDiagram a b (fun x ↦ f x + c) = (sublevelDiagram a b f).shiftDiag c := by
  by_cases hab : a ≤ b
  · by_cases hf : ContinuousOn f (Set.Icc a b)
    · refine sublevelDiagram_eq_of_tendsto_dyadic hab (hf.add continuousOn_const)
        (tendsto_modulusSeq hab hf) fun k ↦ ?_
      change IsBottleneckMatched (gridDiagram (fun i ↦ dyadicVec a b f k i + c)) _ _
      rw [gridDiagram_add_const]
      exact (isBottleneckMatched_dyadicVec_sublevelDiagram hab hf k).shiftDiag c
    · have hfc : ¬ ContinuousOn (fun x ↦ f x + c) (Set.Icc a b) := fun h ↦
        hf ((h.sub (continuousOn_const (c := c))).congr fun _ _ ↦ by simp)
      rw [sublevelDiagram_of_not_continuousOn hfc, sublevelDiagram_of_not_continuousOn hf,
        LocallyFiniteDiagram.zero_shiftDiag]
  · rw [sublevelDiagram_of_le (le_of_not_ge hab), sublevelDiagram_of_le (le_of_not_ge hab),
      LocallyFiniteDiagram.zero_shiftDiag]

/-! ### Piecewise-monotone evaluation, reparametrization, concatenation, and support -/

private lemma exists_sorted_finset_grid {a b : ℝ} (hab : a < b) (S : Finset ℝ)
    (ha : a ∈ S) (hb : b ∈ S) (hIcc : ∀ x ∈ S, x ∈ Set.Icc a b) :
    ∃ (m : ℕ) (u : Fin (m + 1) → ℝ), 0 < m ∧ u 0 = a ∧ u (Fin.last m) = b ∧ StrictMono u ∧
      ∀ x : ℝ, x ∈ S ↔ ∃ p : Fin (m + 1), u p = x := by
  classical
  have hsub : ({a, b} : Finset ℝ) ⊆ S := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hxb
    · exact ha
    · exact Finset.mem_singleton.mp hxb ▸ hb
  have hcard_ge : 2 ≤ S.card := Finset.card_pair hab.ne ▸ Finset.card_le_card hsub
  let m := S.card - 1; have hcard : S.card = m + 1 := by omega
  have hz : 0 < m + 1 := by omega
  let emb := S.orderEmbOfFin hcard
  refine ⟨m, emb, by omega, ?_, ?_, emb.strictMono, fun x ↦ ?_⟩
  · change emb ⟨0, hz⟩ = a; rw [Finset.orderEmbOfFin_zero hcard hz]
    exact le_antisymm (Finset.min'_le _ a ha) (Finset.le_min' _ _ a fun y hy ↦ (hIcc y hy).1)
  · change emb ⟨m + 1 - 1, Nat.sub_lt hz Nat.one_pos⟩ = b; rw [Finset.orderEmbOfFin_last hcard hz]
    exact le_antisymm (Finset.max'_le _ _ b fun y hy ↦ (hIcc y hy).2) (Finset.le_max' _ b hb)
  · exact ⟨fun hx ↦ ⟨(S.orderIsoOfFin hcard).symm ⟨x, hx⟩,
      congrArg Subtype.val ((S.orderIsoOfFin hcard).apply_symm_apply ⟨x, hx⟩)⟩,
      fun ⟨p, hp⟩ ↦ hp ▸ Finset.orderEmbOfFin_mem S hcard p⟩

private lemma exists_dyadic_union_grid {a b : ℝ} (hab : a < b) (k : ℕ) (T : Finset ℝ)
    (hT : ∀ x ∈ T, x ∈ Set.Icc a b) : ∃ (m : ℕ) (u : Fin (m + 1) → ℝ),
      0 < m ∧ u 0 = a ∧ u (Fin.last m) = b ∧ StrictMono u ∧
        (∀ x ∈ T, ∃ p, u p = x) ∧ ∀ i, ∃ p, u p = dyadicPt a b k i := by
  classical
  let S := T ∪ Finset.univ.image (dyadicPt a b k)
  obtain ⟨m, u, hm, hu0, hum, hu_strict, hu_mem⟩ := exists_sorted_finset_grid hab S
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, dyadicPt_zero a b k⟩))
    (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨Fin.last (2 ^ k), Finset.mem_univ _, dyadicPt_last a b k⟩))
    fun x hx ↦ by
      rcases Finset.mem_union.mp hx with hxT | hxd
      · exact hT x hxT
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxd; exact dyadicPt_mem_Icc hab.le k i
  refine ⟨m, u, hm, hu0, hum, hu_strict, fun x hx ↦ (hu_mem x).mp (Finset.mem_union_left _ hx),
    fun i ↦ (hu_mem _).mp ?_⟩
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

private lemma plInterp_refined_dyadic_sub_le {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) {k m : ℕ} {u : Fin (m + 1) → ℝ} (hm : 0 < m)
    (hu0 : u 0 = a) (hum : u (Fin.last m) = b) (hu : StrictMono u)
    (href : ∀ i : Fin (2 ^ k + 1), ∃ p : Fin (m + 1), u p = dyadicPt a b k i)
    {x : ℝ} (hx : x ∈ Set.Icc a b) : |plInterp u (f ∘ u) x - f x| ≤ modulusSeq a b f k := by
  obtain ⟨j, hj⟩ := exists_seg_of_mem_Icc hu hm (by rwa [hu0, hum])
  have hu_Icc : ∀ p, u p ∈ Set.Icc a b := fun p ↦
    ⟨hu0 ▸ hu.monotone (Fin.zero_le p), hum ▸ hu.monotone (Fin.le_last p)⟩
  let mid := (u j.castSucc + u j.succ) / 2
  have hmid : u j.castSucc < mid ∧ mid < u j.succ := by
    have := hu (Fin.castSucc_lt_succ (i := j)); dsimp [mid]; constructor <;> linarith
  obtain ⟨q, hq⟩ := exists_seg_of_mem_Icc (strictMono_dyadicPt hab k) (by positivity)
    (by rw [dyadicPt_zero, dyadicPt_last]
        exact ⟨(hu_Icc j.castSucc).1.trans hmid.1.le, hmid.2.le.trans (hu_Icc j.succ).2⟩)
  have hqL : dyadicPt a b k q.castSucc ≤ u j.castSucc := by
    by_contra hgt; push Not at hgt; obtain ⟨p, hp⟩ := href q.castSucc
    have h1 := hu.lt_iff_lt.mp (hp ▸ hgt); have h2 := hu.lt_iff_lt.mp (hp ▸ hq.1.trans_lt hmid.2)
    have h1' : j.val < p.val := h1; have h2' : p.val < j.val + 1 := h2; omega
  have hqR : u j.succ ≤ dyadicPt a b k q.succ := by
    by_contra hgt; push Not at hgt; obtain ⟨p, hp⟩ := href q.succ
    have h1 := hu.lt_iff_lt.mp (hp ▸ hmid.1.trans_le hq.2); have h2 := hu.lt_iff_lt.mp (hp ▸ hgt)
    have h1' : j.val < p.val := h1; have h2' : p.val < j.val + 1 := h2; omega
  have hstep := dyadicPt_step a b k q
  refine plInterp_dist_le_of_seg hu j hj
    (abs_sub_le_modulusSeq hf (hu_Icc j.castSucc) hx ?_)
    (abs_sub_le_modulusSeq hf (hu_Icc j.succ) hx ?_) <;>
  · rw [abs_le]; constructor <;> linarith [hj.1, hj.2, hqL, hqR, hstep]

/-- **Exact evaluation on piecewise-monotone functions**: if $z_0 = a \le z_1 \le \dots \le z_n = b$
and $f$ is continuous on $[a, b]$ and monotone or antitone on each subinterval $[z_j, z_{j + 1}]$,
then `sublevelDiagram a b f = gridDiagram (fun j ↦ f (z j))`. -/
theorem sublevelDiagram_eq_gridDiagram_of_piecewiseMonotone {a b : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Set.Icc a b)) {n : ℕ} {z : Fin (n + 1) → ℝ}
    (hz0 : z 0 = a) (hzn : z (Fin.last n) = b) (hz_mono : Monotone z)
    (hf_seg : ∀ j : Fin n,
      MonotoneOn f (Set.Icc (z j.castSucc) (z j.succ)) ∨
        AntitoneOn f (Set.Icc (z j.castSucc) (z j.succ))) :
    sublevelDiagram a b f = gridDiagram (fun j ↦ f (z j)) := by
  classical
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [sublevelDiagram_self, show (fun j ↦ f (z j)) = fun _ ↦ f a from funext fun j ↦ by
      have hz_eq : z j = a :=
        le_antisymm (hzn ▸ hz_mono (Fin.le_last j)) (hz0 ▸ hz_mono (Fin.zero_le j))
      rw [hz_eq], gridDiagram_of_const]
  · refine sublevelDiagram_eq_of_tendsto_dyadic hab hf (tendsto_modulusSeq hab hf) fun k ↦ ?_
    obtain ⟨m, u, _, hu0, hum, hu_strict, hu_z, hu_dyad⟩ :=
      exists_dyadic_union_grid hlt k (Finset.univ.image z) fun x hx ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
        exact ⟨hz0 ▸ hz_mono (Fin.zero_le j), hzn ▸ hz_mono (Fin.le_last j)⟩
    have h_fz : gridDiagram (f ∘ u) = gridDiagram (f ∘ z) :=
      gridDiagram_refine_real f hz0 hzn hz_mono hu0 hum hu_strict
        (fun j ↦ hu_z (z j) (Finset.mem_image_of_mem z (Finset.mem_univ j))) hf_seg
    let fk := plInterp (dyadicPt a b k) (dyadicVec a b f k)
    have hfk_eq : fk ∘ dyadicPt a b k = dyadicVec a b f k := by
      ext i; exact plInterp_apply_vertex (strictMono_dyadicPt hlt k) i
    have h_fk : gridDiagram (fk ∘ u) = gridDiagram (dyadicVec a b f k) := by
      rw [← hfk_eq]; exact gridDiagram_refine_real fk (dyadicPt_zero a b k) (dyadicPt_last a b k)
        (strictMono_dyadicPt hlt k).monotone hu0 hum hu_strict hu_dyad
        (plInterp_seg_monotone_or_antitone (strictMono_dyadicPt hlt k))
    rw [show (fun j ↦ f (z j)) = f ∘ z from rfl, ← h_fz, ← h_fk]
    exact isBottleneckMatched_gridDiagram (modulusSeq_nonneg hab hf k) fun p ↦
      plInterp_dyadic_sub_le hlt hf k ⟨hu0 ▸ hu_strict.monotone (Fin.zero_le p),
        hum ▸ hu_strict.monotone (Fin.le_last p)⟩

private lemma exists_monotone_preimage_grid :
    ∀ (m : ℕ) {a b c d : ℝ} {γ : ℝ → ℝ} (_ : a ≤ b) (_ : ContinuousOn γ (Set.Icc a b))
      (_ : γ a = c) (_ : γ b = d) {y : Fin (m + 2) → ℝ} (_ : y 0 = c)
      (_ : y (Fin.last (m + 1)) = d) (_ : Monotone y),
      ∃ x : Fin (m + 2) → ℝ,
        x 0 = a ∧ x (Fin.last (m + 1)) = b ∧ Monotone x ∧ ∀ j : Fin (m + 2), γ (x j) = y j
  | 0, a, b, _, _, γ, hab, _, hγa, hγb, y, hy0, hy1, _ => by
    refine ⟨fun j ↦ if j = 0 then a else b, rfl, by simp [Fin.last], fun i j hij ↦ ?_, fun j ↦ ?_⟩
    · by_cases hi : i = 0 <;> by_cases hj : j = 0
      · simp [hi, hj]
      · simp [hi, hj, hab]
      · exfalso; have hi_pos : 0 < i.val := Nat.pos_of_ne_zero fun h ↦ hi (Fin.ext h)
        have hj0 : j.val = 0 := by rw [hj]; rfl
        exact absurd (Fin.le_def.mp hij) (by omega)
      · simp [hi, hj]
    · by_cases hj : j = 0
      · simp [hj, hγa, hy0]
      · have hne : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
        have hj1 : j = Fin.last 1 := Fin.ext (by dsimp [Fin.last]; omega)
        dsimp only; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, hj1, hγb, hy1]
  | m + 1, a, b, c, d, γ, hab, hγ_cont, hγa, hγb, y, hy0, hy_last, hy_mono => by
    have hym : y ⟨m + 1, by omega⟩ ∈ Set.Icc (γ a) (γ b) := by
      rw [hγa, hγb]; exact ⟨hy0 ▸ hy_mono (Fin.zero_le _), hy_last ▸ hy_mono (Fin.le_last _)⟩
    obtain ⟨t, ht_Icc, hγt⟩ := intermediate_value_Icc hab hγ_cont hym
    obtain ⟨x', hx'0, hx'_last, hx'_mono, hγx'⟩ := exists_monotone_preimage_grid m ht_Icc.1
      (hγ_cont.mono (Set.Icc_subset_Icc_right ht_Icc.2)) hγa hγt (y := fun i ↦ y i.castSucc)
      hy0 rfl (hy_mono.comp fun _ _ h ↦ Fin.castSucc_le_castSucc_iff.mpr h)
    refine ⟨snocReal x' b, (snocReal_zero x' b).trans hx'0, snocReal_last x' b,
      monotone_snocReal hx'_mono (hx'_last.le.trans ht_Icc.2), fun j ↦ ?_⟩
    by_cases hj : j = Fin.last (m + 2)
    · subst hj; rw [snocReal_last, hγb, hy_last]
    · obtain ⟨qj, rfl⟩ := Fin.eq_castSucc_of_ne_last hj; rw [snocReal_castSucc]; exact hγx' qj

private lemma gridDiagram_finCongr {n₁ n₂ : ℕ} (h : n₁ = n₂) (v : Fin (n₂ + 1) → ℝ) :
    gridDiagram (fun j : Fin (n₁ + 1) ↦ v (finCongr (congrArg (· + 1) h) j)) = gridDiagram v := by
  subst h; rfl

/-- **Monotone reparametrization invariance**: if $\gamma : [a, b] \to [c, d]$ is continuous and
non-decreasing with $\gamma(a) = c$ and $\gamma(b) = d$, then
`sublevelDiagram a b (f ∘ γ) = sublevelDiagram c d f`. -/
theorem sublevelDiagram_comp_monotoneOn {a b c d : ℝ} {f γ : ℝ → ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hf : ContinuousOn f (Set.Icc c d))
    (hγ_cont : ContinuousOn γ (Set.Icc a b)) (hγ_mono : MonotoneOn γ (Set.Icc a b))
    (hγa : γ a = c) (hγb : γ b = d) :
    sublevelDiagram a b (f ∘ γ) = sublevelDiagram c d f := by
  have hmaps : Set.MapsTo γ (Set.Icc a b) (Set.Icc c d) := fun t ht ↦
    ⟨hγa ▸ hγ_mono ⟨le_rfl, hab⟩ ht ht.1, hγb ▸ hγ_mono ht ⟨hab, le_rfl⟩ ht.2⟩
  have hfγ_cont := hf.comp hγ_cont hmaps
  rcases eq_or_lt_of_le hcd with rfl | hcd_lt
  · rw [sublevelDiagram_self, sublevelDiagram_congr (g := fun _ ↦ f c) fun t ht ↦ by
      simp [le_antisymm (hmaps ht).2 (hmaps ht).1], sublevelDiagram_const]
  · refine eq_of_isBottleneckMatched_zero (isBottleneckMatched_of_tendsto_seq _ _ le_rfl
      (by simpa using (tendsto_modulusSeq hcd hf).add (tendsto_modulusSeq hcd hf)) fun k ↦ ?_)
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    let m := 2 ^ k - 1; have hm1 : m + 1 = 2 ^ k := by omega
    let eFin : Fin (m + 2) ≃ Fin (2 ^ k + 1) := finCongr (congrArg (· + 1) hm1)
    let y : Fin (m + 2) → ℝ := fun j ↦ dyadicPt c d k (eFin j)
    have hy_last : y (Fin.last (m + 1)) = d := by
      have h : eFin (Fin.last (m + 1)) = Fin.last (2 ^ k) :=
        Fin.ext (by dsimp [eFin, Fin.last]; omega)
      dsimp [y]; rw [h, dyadicPt_last]
    obtain ⟨x, hx0, hx_last, hx_mono, hγx⟩ := exists_monotone_preimage_grid m hab hγ_cont hγa hγb
      (dyadicPt_zero c d k) hy_last fun _ _ hij ↦ (strictMono_dyadicPt hcd_lt k).monotone hij
    let fk := plInterp (dyadicPt c d k) (dyadicVec c d f k)
    have hfk_cont := continuous_plInterp (v := dyadicVec c d f k) (strictMono_dyadicPt hcd_lt k)
    have hcd_fk : sublevelDiagram c d fk = gridDiagram (dyadicVec c d f k) := by
      rw [sublevelDiagram_eq_gridDiagram_of_piecewiseMonotone hcd hfk_cont.continuousOn
        (dyadicPt_zero c d k) (dyadicPt_last c d k) (strictMono_dyadicPt hcd_lt k).monotone
        (plInterp_seg_monotone_or_antitone (strictMono_dyadicPt hcd_lt k))]
      congr 1; ext i; exact plInterp_apply_vertex (strictMono_dyadicPt hcd_lt k) i
    have hab_fk : sublevelDiagram a b (fk ∘ γ) = gridDiagram (dyadicVec c d f k) := by
      have hseg : ∀ j : Fin (m + 1), MonotoneOn (fk ∘ γ) (Set.Icc (x j.castSucc) (x j.succ)) ∨
          AntitoneOn (fk ∘ γ) (Set.Icc (x j.castSucc) (x j.succ)) := fun j ↦ by
        let q : Fin (2 ^ k) := ⟨j.val, by have := j.isLt; omega⟩
        have hx_sub : Set.Icc (x j.castSucc) (x j.succ) ⊆ Set.Icc a b := fun t ht ↦
          ⟨hx0 ▸ (hx_mono (Fin.zero_le _)).trans ht.1,
            ht.2.trans (hx_last ▸ hx_mono (Fin.le_last _))⟩
        have hγL : γ (x j.castSucc) = dyadicPt c d k q.castSucc := by
          have he : eFin j.castSucc = q.castSucc := Fin.ext rfl
          simpa [y, he] using hγx j.castSucc
        have hγR : γ (x j.succ) = dyadicPt c d k q.succ := by
          have he : eFin j.succ = q.succ := Fin.ext rfl
          simpa [y, he] using hγx j.succ
        have hγ_maps : Set.MapsTo γ (Set.Icc (x j.castSucc) (x j.succ))
            (Set.Icc (dyadicPt c d k q.castSucc) (dyadicPt c d k q.succ)) := fun t ht ↦
          ⟨hγL ▸ hγ_mono (hx_sub ⟨le_rfl, hx_mono (Fin.castSucc_le_succ j)⟩) (hx_sub ht) ht.1,
            hγR ▸ hγ_mono (hx_sub ht) (hx_sub ⟨hx_mono (Fin.castSucc_le_succ j), le_rfl⟩) ht.2⟩
        rcases plInterp_seg_monotone_or_antitone (strictMono_dyadicPt hcd_lt k) q with hinc | hdec
        · exact Or.inl fun u hu v hv huv ↦
            hinc (hγ_maps hu) (hγ_maps hv) (hγ_mono (hx_sub hu) (hx_sub hv) huv)
        · exact Or.inr fun u hu v hv huv ↦
            hdec (hγ_maps hu) (hγ_maps hv) (hγ_mono (hx_sub hu) (hx_sub hv) huv)
      rw [sublevelDiagram_eq_gridDiagram_of_piecewiseMonotone hab
        (hfk_cont.continuousOn.comp hγ_cont (Set.mapsTo_univ _ _)) hx0 hx_last hx_mono hseg,
        show (fun j ↦ (fk ∘ γ) (x j)) = fun j ↦ dyadicVec c d f k (eFin j) from funext fun j ↦ by
          dsimp [Function.comp_apply]; rw [hγx j]
          exact plInterp_apply_vertex (strictMono_dyadicPt hcd_lt k) (eFin j),
        gridDiagram_finCongr hm1]
    have hmL := isBottleneckMatched_sublevelDiagram hab hfγ_cont
      (hfk_cont.continuousOn.comp hγ_cont (Set.mapsTo_univ _ _)) (modulusSeq_nonneg hcd hf k)
      fun t ht ↦ abs_sub_comm (fk (γ t)) (f (γ t)) ▸ plInterp_dyadic_sub_le hcd_lt hf k (hmaps ht)
    have hmR := isBottleneckMatched_sublevelDiagram hcd hfk_cont.continuousOn hf
      (modulusSeq_nonneg hcd hf k) fun u hu ↦ plInterp_dyadic_sub_le hcd_lt hf k hu
    rw [hab_fk] at hmL; rw [hcd_fk] at hmR; exact hmL.trans hmR

/-- **Concatenation additivity at a shared global maximum**: if $a \le b \le c$, $f$ is continuous
on $[a, c]$, $f(b) = M$, and $f(x) \le M$ for all $x \in [a, c]$, then
`sublevelDiagram a c f = sublevelDiagram a b f + sublevelDiagram b c f`. -/
theorem sublevelDiagram_concat_at_max {a b c M : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hf : ContinuousOn f (Set.Icc a c))
    (hfb : f b = M) (hmax : ∀ x ∈ Set.Icc a c, f x ≤ M) :
    sublevelDiagram a c f = sublevelDiagram a b f + sublevelDiagram b c f := by
  let γ : ℝ → ℝ := fun t ↦
    if t ≤ (1 / 2 : ℝ) then a + 2 * t * (b - a) else b + (2 * t - 1) * (c - b)
  have hγ_cont : Continuous γ := Continuous.if_le (by fun_prop) (by fun_prop) continuous_id
    continuous_const fun t ht ↦ by subst ht; ring
  have hγ_mono : Monotone γ := fun _ _ ht ↦ by dsimp [γ]; split_ifs <;> nlinarith
  have hγ0 : γ 0 = a := by dsimp [γ]; norm_num
  have hγhalf : γ (1 / 2) = b := by dsimp [γ]; norm_num
  have hγ1 : γ 1 = c := by dsimp [γ]; norm_num
  rw [← sublevelDiagram_comp_monotoneOn zero_le_one (hab.trans hbc) hf hγ_cont.continuousOn
      (hγ_mono.monotoneOn _) hγ0 hγ1,
    ← sublevelDiagram_comp_monotoneOn (by norm_num : (0 : ℝ) ≤ 1 / 2) hab
      (hf.mono (Set.Icc_subset_Icc_right hbc)) hγ_cont.continuousOn (hγ_mono.monotoneOn _)
      hγ0 hγhalf,
    ← sublevelDiagram_comp_monotoneOn (by norm_num : (1 / 2 : ℝ) ≤ 1) hbc
      (hf.mono (Set.Icc_subset_Icc_left hab)) hγ_cont.continuousOn (hγ_mono.monotoneOn _)
      hγhalf hγ1]
  let g := f ∘ γ
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    hf.comp hγ_cont.continuousOn fun t ht ↦ ⟨hγ0 ▸ hγ_mono ht.1, hγ1 ▸ hγ_mono ht.2⟩
  have hgL := hg_cont.mono (Set.Icc_subset_Icc_right (by norm_num : (1 / 2 : ℝ) ≤ 1))
  have hgR := hg_cont.mono (Set.Icc_subset_Icc_left (by norm_num : (0 : ℝ) ≤ 1 / 2))
  refine eq_of_isBottleneckMatched_zero (isBottleneckMatched_of_tendsto_seq _ _ le_rfl
    (by
      simpa using ((tendsto_modulusSeq zero_le_one hg_cont).comp
        (Filter.tendsto_add_atTop_nat 1)).add
        ((tendsto_modulusSeq (by norm_num) hgL).max (tendsto_modulusSeq (by norm_num) hgR)))
    fun k ↦ ?_)
  have hpow : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by ring
  let vTot : Fin (2 ^ k + 2 ^ k + 1) → ℝ := fun idx ↦
    dyadicVec 0 1 g (k + 1) (finCongr (congrArg (· + 1) hpow) idx)
  have hne : (2 : ℝ) ^ k ≠ 0 := by positivity
  have hconcat : gridDiagram vTot =
      gridDiagram (dyadicVec 0 (1 / 2) g k) + gridDiagram (dyadicVec (1 / 2) 1 g k) := by
    refine gridDiagram_concat_at_max (M := M) (fun i ↦ ?_) (fun j ↦ ?_) ?_ ?_ (fun i ↦ ?_)
      (fun j ↦ ?_)
    · dsimp [vTot, dyadicVec]; congr 1; field_simp [hne]; ring
    · dsimp [vTot, dyadicVec]; congr 1; push_cast; field_simp [hne]; ring
    · dsimp [dyadicVec, Fin.last]
      rw [show (0 : ℝ) + (1 / 2 - 0) * ((2 ^ k : ℕ) : ℝ) / (2 ^ k : ℝ) = 1 / 2 by
        push_cast; field_simp [hne]; ring]; dsimp [g]; rw [hγhalf, hfb]
    · dsimp [dyadicVec]
      rw [show (1 / 2 : ℝ) + (1 - 1 / 2) * ((0 : ℕ) : ℝ) / (2 ^ k : ℝ) = 1 / 2 by simp]
      dsimp [g]; rw [hγhalf, hfb]
    · have ht := dyadicPt_mem_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) k i
      exact hmax _ ⟨hγ0 ▸ hγ_mono ht.1, hγ1 ▸ hγ_mono (ht.2.trans (by norm_num))⟩
    · have ht := dyadicPt_mem_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1) k j
      exact hmax _ ⟨hγ0 ▸ hγ_mono ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans ht.1), hγ1 ▸ hγ_mono ht.2⟩
  have hmC := (isBottleneckMatched_dyadicVec_sublevelDiagram zero_le_one hg_cont (k + 1)).symm
  rw [← gridDiagram_finCongr hpow (dyadicVec 0 1 g (k + 1)), hconcat] at hmC
  have hmL := isBottleneckMatched_dyadicVec_sublevelDiagram (by norm_num : (0 : ℝ) ≤ 1 / 2) hgL k
  have hmR := isBottleneckMatched_dyadicVec_sublevelDiagram (by norm_num : (1 / 2 : ℝ) ≤ 1) hgR k
  have hmBoth : IsBottleneckMatched
      (gridDiagram (dyadicVec 0 (1 / 2) g k) + gridDiagram (dyadicVec (1 / 2) 1 g k))
      (sublevelDiagram 0 (1 / 2) (f ∘ γ) + sublevelDiagram (1 / 2) 1 (f ∘ γ))
      (max (modulusSeq 0 (1 / 2) g k) (modulusSeq (1 / 2) 1 g k)) := hmL.add_max hmR
  simpa only [one_div] using hmC.trans hmBoth

/-- Every point $(b_*, d_*)$ in `(sublevelDiagram a b f).supp` satisfies
$\inf_{[a, b]} f \le b_*$ and $d_* \le \sup_{[a, b]} f$. -/
theorem supp_sublevelDiagram_subset_Icc {a b : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Set.Icc a b)) {p : ℝ × ℝ}
    (hp : p ∈ (sublevelDiagram a b f).supp) :
    sInf (f '' Set.Icc a b) ≤ p.1 ∧ p.2 ≤ sSup (f '' Set.Icc a b) := by
  refine supp_subset_Icc_of_tendsto_matched (tendsto_modulusSeq hab hf)
    (isBottleneckMatched_dyadicVec_sublevelDiagram hab hf) (fun k q hq ↦ ?_) hp
  obtain ⟨h1, h2⟩ := supp_gridDiagram_subset_Icc (dyadicVec a b f k) hq
  exact ⟨(Finset.le_inf' _ _ fun i _ ↦
      csInf_le (isCompact_Icc.bddBelow_image hf) ⟨_, dyadicPt_mem_Icc hab k i, rfl⟩).trans h1,
    h2.trans (Finset.sup'_le _ _ fun i _ ↦
      le_csSup (isCompact_Icc.bddAbove_image hf) ⟨_, dyadicPt_mem_Icc hab k i, rfl⟩)⟩

/-- Whenever $\inf_{[a, b]} f < \sup_{[a, b]} f$, the global extremum pair
$(\inf_{[a, b]} f, \sup_{[a, b]} f)$ belongs to `(sublevelDiagram a b f).supp`. -/
theorem min_max_mem_supp_sublevelDiagram {a b : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Set.Icc a b))
    (hlt : sInf (f '' Set.Icc a b) < sSup (f '' Set.Icc a b)) :
    (sInf (f '' Set.Icc a b), sSup (f '' Set.Icc a b)) ∈ (sublevelDiagram a b f).supp := by
  classical
  have hab_lt : a < b := lt_of_le_of_ne hab fun heq ↦ by subst heq; simp [Set.Icc_self] at hlt
  have hne : (Set.Icc a b).Nonempty := Set.nonempty_Icc.mpr hab
  obtain ⟨xmin, hxmin_mem, hxmin⟩ := isCompact_Icc.exists_isMinOn hne hf
  obtain ⟨xmax, hxmax_mem, hxmax⟩ := isCompact_Icc.exists_isMaxOn hne hf
  have hmin_eq : f xmin = sInf (f '' Set.Icc a b) := le_antisymm
    (le_csInf (hne.image f) (by rintro _ ⟨_, hy, rfl⟩; exact hxmin hy))
    (csInf_le (isCompact_Icc.bddBelow_image hf) ⟨xmin, hxmin_mem, rfl⟩)
  have hmax_eq : f xmax = sSup (f '' Set.Icc a b) := le_antisymm
    (le_csSup (isCompact_Icc.bddAbove_image hf) ⟨xmax, hxmax_mem, rfl⟩)
    (csSup_le (hne.image f) (by rintro _ ⟨_, hy, rfl⟩; exact hxmax hy))
  have hex : ∀ k, ∃ Dk : LocallyFiniteDiagram,
      IsBottleneckMatched Dk (sublevelDiagram a b f) (modulusSeq a b f k) ∧
        (sInf (f '' Set.Icc a b), sSup (f '' Set.Icc a b)) ∈ Dk.supp := fun k ↦ by
    obtain ⟨m, u, hm, hu0, hum, hu_strict, hu_T, hu_dyad⟩ :=
      exists_dyadic_union_grid hab_lt k {xmin, xmax} fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · exact hxmin_mem
        · exact Finset.mem_singleton.mp hx1 ▸ hxmax_mem
    have hgk_eq : sublevelDiagram a b (plInterp u (f ∘ u)) = gridDiagram (f ∘ u) := by
      rw [sublevelDiagram_eq_gridDiagram_of_piecewiseMonotone hab
        (continuous_plInterp hu_strict).continuousOn hu0 hum hu_strict.monotone
        (plInterp_seg_monotone_or_antitone hu_strict)]
      congr 1; ext p; exact plInterp_apply_vertex hu_strict p
    obtain ⟨pmin, hpmin⟩ := hu_T xmin (Finset.mem_insert_self _ _)
    obtain ⟨pmax, hpmax⟩ := hu_T xmax (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hu_Icc : ∀ p, u p ∈ Set.Icc a b := fun p ↦
      ⟨hu0 ▸ hu_strict.monotone (Fin.zero_le p), hum ▸ hu_strict.monotone (Fin.le_last p)⟩
    have hinf_u : Finset.univ.inf' Finset.univ_nonempty (f ∘ u) = sInf (f '' Set.Icc a b) :=
      le_antisymm (hmin_eq ▸ hpmin ▸ Finset.inf'_le _ (Finset.mem_univ pmin))
        (Finset.le_inf' _ _ fun p _ ↦ hmin_eq ▸ hxmin (hu_Icc p))
    have hsup_u : Finset.univ.sup' Finset.univ_nonempty (f ∘ u) = sSup (f '' Set.Icc a b) :=
      le_antisymm (Finset.sup'_le _ _ fun p _ ↦ hmax_eq ▸ hxmax (hu_Icc p))
        (hmax_eq ▸ hpmax ▸ Finset.le_sup' (f ∘ u) (Finset.mem_univ pmax))
    refine ⟨gridDiagram (f ∘ u), hgk_eq ▸ isBottleneckMatched_sublevelDiagram hab
      (continuous_plInterp hu_strict).continuousOn hf (modulusSeq_nonneg hab hf k)
      (fun x hx ↦ plInterp_refined_dyadic_sub_le hab_lt hf hm hu0 hum hu_strict hu_dyad hx), ?_⟩
    rw [← hinf_u, ← hsup_u]; exact min_max_mem_supp_gridDiagram (by rwa [hinf_u, hsup_u])
  choose Dseq hmatch hmem using hex
  exact mem_supp_of_tendsto_matched hlt (tendsto_modulusSeq hab hf) hmatch hmem

private lemma gridDiagram_snocReal_of_ge_last_le_sup {m : ℕ} {v : Fin (m + 1) → ℝ} {val : ℝ}
    (hge : v (Fin.last m) ≤ val) (hle : val ≤ Finset.univ.sup' Finset.univ_nonempty v) :
    gridDiagram (snocReal v val) = gridDiagram v := by
  classical
  let w := snocReal v val
  apply eq_of_rectCount_eq; intro r s hrs
  rw [rectCount_gridDiagram w hrs, rectCount_gridDiagram v hrs, gridRectCount_eq, gridRectCount_eq]
  have hsup : Finset.univ.sup' Finset.univ_nonempty w =
      Finset.univ.sup' Finset.univ_nonempty v := le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by
    by_cases hi : i = Fin.last (m + 1)
    · subst hi; simp [w, hle]
    · obtain ⟨q, rfl⟩ := Fin.eq_castSucc_of_ne_last hi
      simp [w, Finset.le_sup' v (Finset.mem_univ q)])
    (by obtain ⟨q, _, hq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty v
        exact hq ▸ snocReal_castSucc v val q ▸ Finset.le_sup' w (Finset.mem_univ q.castSucc))
  rw [hsup]; split_ifs with hs
  · have hno_last : ¬ IsLeftEndMeeting w r s (Fin.last (m + 1)) := by
      rw [isLeftEndMeeting_iff]; rintro ⟨hprev, j, hlj, _, hj⟩
      rcases le_antisymm (Fin.le_last j) hlj with rfl
      have hp := hprev (Nat.succ_pos m)
      have heq : (⟨(Fin.last (m + 1)).val - 1, by omega⟩ : Fin (m + 2)) =
          (Fin.last m).castSucc := rfl
      rw [heq] at hp; simp only [w, snocReal_castSucc, snocReal_last] at hp hj; linarith
    have hiff : ∀ q : Fin (m + 1), IsLeftEndMeeting w r s q.castSucc ↔ IsLeftEndMeeting v r s q :=
      fun q ↦ by
      simp only [isLeftEndMeeting_iff]
      have hpe : ∀ hq : 0 < q.val, w ⟨q.castSucc.val - 1, by omega⟩ = v ⟨q.val - 1, by omega⟩ :=
        fun hq ↦ snocReal_castSucc v val ⟨q.val - 1, by omega⟩
      refine ⟨fun ⟨hp, j, hqj, hseg, hj⟩ ↦ ⟨fun hq ↦ hpe hq ▸ hp hq, ?_⟩,
        fun ⟨hp, j₀, hqj, hseg, hj⟩ ↦ ⟨fun hq ↦ (hpe hq).symm ▸ hp hq, j₀.castSucc,
          Fin.castSucc_le_castSucc_iff.mpr hqj, fun k hqk hkj ↦ ?_, by simpa [w] using hj⟩⟩
      · by_cases hjt : j = Fin.last (m + 1)
        · subst hjt; exact ⟨Fin.last m, Fin.le_last q, fun k hqk _ ↦ by
            simpa [w] using hseg k.castSucc (Fin.castSucc_le_castSucc_iff.mpr hqk)
              (Fin.le_last k.castSucc), by simp only [w, snocReal_last] at hj; linarith⟩
        · obtain ⟨j₀, rfl⟩ := Fin.eq_castSucc_of_ne_last hjt
          exact ⟨j₀, Fin.castSucc_le_castSucc_iff.mp hqj, fun k hqk hkj ↦ by
            simpa [w] using hseg k.castSucc (Fin.castSucc_le_castSucc_iff.mpr hqk)
              (Fin.castSucc_le_castSucc_iff.mpr hkj), by simpa [w] using hj⟩
      · obtain ⟨k₀, rfl⟩ := Fin.eq_castSucc_of_ne_last
          (ne_of_lt (lt_of_le_of_lt hkj (Fin.castSucc_lt_last j₀)))
        simpa [w] using hseg k₀ (Fin.castSucc_le_castSucc_iff.mp hqk)
          (Fin.castSucc_le_castSucc_iff.mp hkj)
    exact Nat.card_congr
      { toFun := fun ⟨l, hl⟩ ↦ ⟨⟨l.val, lt_of_le_of_ne (Nat.lt_succ_iff.mp l.isLt)
          fun h ↦ hno_last ((Fin.ext (a := l) (b := Fin.last (m + 1)) h) ▸ hl)⟩, (hiff _).mp hl⟩
        invFun := fun ⟨q, hq⟩ ↦ ⟨q.castSucc, (hiff q).mpr hq⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  · rfl

/-- **Right-endpoint restriction on a monotone tail**: if $a \le b \le c$, $f$ is continuous on
$[a, c]$ and non-decreasing on $[b, c]$ with $f(c) \le \sup_{[a, b]} f$, then
`sublevelDiagram a c f = sublevelDiagram a b f`. -/
theorem sublevelDiagram_restrict_right_of_monotoneOn {a b c : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hf : ContinuousOn f (Set.Icc a c))
    (hmono : MonotoneOn f (Set.Icc b c)) (hfc : f c ≤ sSup (f '' Set.Icc a b)) :
    sublevelDiagram a c f = sublevelDiagram a b f := by
  classical
  rcases eq_or_lt_of_le hbc with rfl | hbc_lt
  · rfl
  · rcases eq_or_lt_of_le hab with rfl | hab_lt
    · rw [Set.Icc_self, Set.image_singleton, csSup_singleton] at hfc
      have hc : Set.EqOn f (fun _ ↦ f a) (Set.Icc a c) := fun x hx ↦
        le_antisymm ((hmono hx ⟨hbc, le_rfl⟩ hx.2).trans hfc) (hmono ⟨le_rfl, hbc⟩ hx hx.1)
      rw [sublevelDiagram_self, sublevelDiagram_congr hc, sublevelDiagram_const]
    · have hfab := hf.mono (Set.Icc_subset_Icc_right hbc)
      obtain ⟨xmax, hxmax_mem, hxmax⟩ :=
        isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab) hfab
      have hmax_eq : f xmax = sSup (f '' Set.Icc a b) := le_antisymm
        (le_csSup (isCompact_Icc.bddAbove_image hfab) ⟨xmax, hxmax_mem, rfl⟩)
        (csSup_le ((Set.nonempty_Icc.mpr hab).image f) (by rintro _ ⟨_, hy, rfl⟩; exact hxmax hy))
      let fExt : ℝ → ℝ := fun x ↦ f (min (max x a) c)
      have hfExt_cont : Continuous fExt :=
        hf.comp_continuous ((continuous_id.max continuous_const).min continuous_const) fun _ ↦
          ⟨le_min (le_max_right _ _) (hab.trans hbc), min_le_right _ _⟩
      have hfExt_eq : ∀ x ∈ Set.Icc a c, fExt x = f x := fun x hx ↦ by
        dsimp [fExt]; rw [max_eq_left hx.1, min_eq_left hx.2]
      refine eq_of_isBottleneckMatched_zero (isBottleneckMatched_of_tendsto_seq _ _ le_rfl
        (by simpa using (tendsto_modulusSeq hab hfab).add (tendsto_modulusSeq hab hfab)) fun k ↦ ?_)
      obtain ⟨m, u, hm, hu0, hum, hu_strict, hu_T, hu_dyad⟩ :=
        exists_dyadic_union_grid hab_lt k {xmax} fun x hx ↦ Finset.mem_singleton.mp hx ▸ hxmax_mem
      let gk := plInterp u (f ∘ u); let hk : ℝ → ℝ := fun x ↦ if x ≤ b then gk x else fExt x
      have hgk_b : gk b = f b := by
        simpa [gk, hum] using plInterp_apply_vertex (v := f ∘ u) hu_strict (Fin.last m)
      have hhk_cont : Continuous hk := Continuous.if_le (continuous_plInterp hu_strict) hfExt_cont
        continuous_id continuous_const fun t ht ↦ by rw [ht, hgk_b, hfExt_eq b ⟨hab, hbc⟩]
      have hhk_ab : sublevelDiagram a b hk = gridDiagram (f ∘ u) := by
        rw [sublevelDiagram_congr (g := gk) fun x hx ↦ ite_eq_left_iff.mpr fun hn ↦ (hn hx.2).elim,
          sublevelDiagram_eq_gridDiagram_of_piecewiseMonotone hab
            (continuous_plInterp hu_strict).continuousOn hu0 hum hu_strict.monotone
            (plInterp_seg_monotone_or_antitone hu_strict)]
        congr 1; ext p; exact plInterp_apply_vertex hu_strict p
      let u' := snocReal u c
      have hhk_seg : ∀ j : Fin (m + 1), MonotoneOn hk (Set.Icc (u' j.castSucc) (u' j.succ)) ∨
          AntitoneOn hk (Set.Icc (u' j.castSucc) (u' j.succ)) := fun j ↦ by
        by_cases hj : j = Fin.last m
        · subst hj; rw [show u' (Fin.last m).castSucc = b by simp [u', hum],
            show u' (Fin.last m).succ = c from snocReal_last u c]
          have heq : Set.EqOn hk f (Set.Icc b c) := fun x hx ↦ by
            dsimp [hk]; rcases eq_or_lt_of_le hx.1 with rfl | hgt
            · rw [ite_eq_left_iff.mpr fun hn ↦ (hn le_rfl).elim, hgk_b]
            · rw [ite_eq_right_iff.mpr fun hle ↦ (not_lt_of_ge hle hgt).elim,
                hfExt_eq x ⟨hab.trans hx.1, hx.2⟩]
          exact Or.inl fun x hx y hy hxy ↦ by rw [heq hx, heq hy]; exact hmono hx hy hxy
        · obtain ⟨q, rfl⟩ := Fin.eq_castSucc_of_ne_last hj
          rw [show u' q.castSucc.castSucc = u q.castSucc from snocReal_castSucc u c q.castSucc,
            show u' q.castSucc.succ = u q.succ from snocReal_castSucc u c q.succ]
          have heq : Set.EqOn hk gk (Set.Icc (u q.castSucc) (u q.succ)) := fun x hx ↦
            ite_eq_left_iff.mpr fun hn ↦
              (hn (hx.2.trans (hum ▸ hu_strict.monotone (Fin.le_last q.succ)))).elim
          rcases plInterp_seg_monotone_or_antitone (v := f ∘ u) hu_strict q with hinc | hdec
          · exact Or.inl fun x hx y hy hxy ↦ by rw [heq hx, heq hy]; exact hinc hx hy hxy
          · exact Or.inr fun x hx y hy hxy ↦ by rw [heq hx, heq hy]; exact hdec hx hy hxy
      have hhk_ac : sublevelDiagram a c hk = gridDiagram (f ∘ u) := by
        rw [sublevelDiagram_eq_gridDiagram_of_piecewiseMonotone (hab.trans hbc)
          hhk_cont.continuousOn ((snocReal_zero u c).trans hu0) (snocReal_last u c)
          (monotone_snocReal hu_strict.monotone (hum.le.trans hbc)) hhk_seg]
        have hvals : (fun j ↦ hk (u' j)) = snocReal (f ∘ u) (f c) := by
          ext j; by_cases hj : j = Fin.last (m + 1)
          · subst hj; simp [u', hk, ite_eq_right_iff.mpr fun hle ↦ (not_lt_of_ge hle hbc_lt).elim,
              hfExt_eq c ⟨hab.trans hbc, le_rfl⟩]
          · obtain ⟨q, rfl⟩ := Fin.eq_castSucc_of_ne_last hj; dsimp [u', hk]
            rw [snocReal_castSucc, snocReal_castSucc, ite_eq_left_iff.mpr fun hn ↦
              (hn (hum ▸ hu_strict.monotone (Fin.le_last q))).elim]
            exact plInterp_apply_vertex (v := f ∘ u) hu_strict q
        obtain ⟨pmax, hpmax⟩ := hu_T xmax (Finset.mem_singleton_self _)
        rw [hvals, gridDiagram_snocReal_of_ge_last_le_sup
          (by dsimp; rw [hum]; exact hmono ⟨le_rfl, hbc⟩ ⟨hbc, le_rfl⟩ hbc)
          (hfc.trans (hmax_eq ▸ hpmax ▸ Finset.le_sup' (f ∘ u) (Finset.mem_univ pmax)))]
      have herr_ac : ∀ x ∈ Set.Icc a c, |f x - hk x| ≤ modulusSeq a b f k := fun x hx ↦ by
        dsimp [hk]; by_cases hxb : x ≤ b
        · rw [ite_eq_left_iff.mpr fun hn ↦ (hn hxb).elim, abs_sub_comm]
          exact plInterp_refined_dyadic_sub_le hab_lt hfab hm hu0 hum hu_strict hu_dyad ⟨hx.1, hxb⟩
        · rw [ite_eq_right_iff.mpr fun hle ↦ (hxb hle).elim, hfExt_eq x hx, sub_self, abs_zero]
          exact modulusSeq_nonneg hab hfab k
      have hm1 := isBottleneckMatched_sublevelDiagram (hab.trans hbc) hf hhk_cont.continuousOn
        (modulusSeq_nonneg hab hfab k) herr_ac
      have hm2 := isBottleneckMatched_sublevelDiagram hab hhk_cont.continuousOn hfab
        (modulusSeq_nonneg hab hfab k) fun x hx ↦
          abs_sub_comm (f x) (hk x) ▸ herr_ac x ⟨hx.1, hx.2.trans hbc⟩
      rw [hhk_ac] at hm1; rw [hhk_ab] at hm2; exact hm1.trans hm2

end AlgebraicTopology
