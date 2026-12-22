module

public import PaperLib.Topology.MetricSpace.ThompsonCone

/-!
# Iterative Convergence, Eventually-Invariant Contractions, and Product Orthant Boxes

This module extends the Thompson part-metric fixed-point theory from
`PaperLib.Topology.MetricSpace.ThompsonCone` with:
1. Closed coordinate orthant boxes `Metric.piIccBox`, their nonemptiness, closedness, compactness,
   inclusion in `Metric.PosOrthant`, and logarithmic Thompson-diameter bound
   `Metric.thompsonDist_le_log_div_of_mem_piIccBox`.
2. Iterative geometric convergence `Metric.tendsto_iterate_isFixedPt_of_thompson_contraction` and
   global convergence for eventually-invariant (finite-step absorbing) contractions
   `Metric.existsUnique_isFixedPt_of_thompson_eventually_contraction`.
3. Product orthant geometry on disjoint sums $\iota_1 \oplus \iota_2$:
   `Metric.sumElim_mem_posOrthant_iff`, `Metric.thompsonDist_sumElim_eq_max`,
   `Metric.sumElimBox`, and coupled alternating contraction convergence
   `Metric.existsUnique_isFixedPt_sumElim_alternating`.

## Main declarations

- `Metric.piIccBox`, `Metric.piIccBox_def`, `Metric.mem_piIccBox_iff`, `Metric.nonempty_piIccBox`,
  `Metric.isClosed_piIccBox`, `Metric.isCompact_piIccBox`, `Metric.piIccBox_subset_posOrthant`,
  `Metric.thompsonDist_le_log_div_of_mem_piIccBox`: closed coordinate intervals $[L, U]^\iota$ in
  $\mathbb{R}^\iota$ and their Thompson-metric diameter bound $\log(U / L)$.
- `Metric.tendsto_iterate_isFixedPt_of_thompson_contraction`: geometric convergence
  $P^n(x_0) \to x^*$ in both the ambient product topology and `Metric.thompsonDist` for
  contractions on a nonempty closed subset $K \subseteq \mathrm{PosOrthant}(\iota)$.
- `Metric.existsUnique_isFixedPt_of_thompson_eventually_contraction`: global uniqueness and
  convergence on all of `Metric.PosOrthant ι` when $P^m(\mathrm{PosOrthant}(\iota)) \subseteq K$
  for some $m \in \mathbb{N}$.
- `Metric.sumElim_mem_posOrthant_iff`, `Metric.thompsonDist_sumElim_eq_max`, `Metric.sumElimBox`,
  `Metric.sumElimBox_def`, `Metric.mem_sumElimBox_iff`, `Metric.sumElim_mem_sumElimBox_iff`,
  `Metric.nonempty_sumElimBox`, `Metric.isClosed_sumElimBox`,
  `Metric.sumElimBox_subset_posOrthant`, `Metric.existsUnique_isFixedPt_sumElim_alternating`:
  product-orthant decomposition on $\iota_1 \oplus \iota_2$ and coupled alternating contraction
  convergence.
- `Metric.existsUnique_isFixedPt_eventually_contraction_finTwo`,
  `Metric.not_global_thompson_contraction_finTwo`,
  `Metric.thompsonDist_sumElim_finTwo_witness`: positive and negative witnesses on `Fin 2`.

## References

* Kuilong Yang, Zengfu Wang, Hua Lan, *On the Convergence of Belief Propagation for Multipath
  Data Association in Target Tracking*, arXiv:2607.08521 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Metric

/-! ### Closed Orthant Boxes -/

section PiIccBox

variable {ι : Type*}

/-- The closed coordinate box $\{x : \iota \to \mathbb{R} \mid \forall i,\; L \le x_i \le U\}$ in
$\mathbb{R}^\iota$. -/
def piIccBox (ι : Type*) (L U : ℝ) : Set (ι → ℝ) :=
  Set.univ.pi fun _ ↦ Set.Icc L U

lemma piIccBox_def (ι : Type*) (L U : ℝ) :
    piIccBox ι L U = Set.univ.pi fun _ ↦ Set.Icc L U :=
  rfl

@[simp, grind =]
lemma mem_piIccBox_iff {L U : ℝ} {x : ι → ℝ} :
    x ∈ piIccBox ι L U ↔ ∀ i, L ≤ x i ∧ x i ≤ U := by
  rw [piIccBox_def, Set.mem_univ_pi]
  simp only [Set.mem_Icc]

/-- Whenever $L \le U$, the closed coordinate box `Metric.piIccBox ι L U` is nonempty. -/
theorem nonempty_piIccBox {L U : ℝ} (hLU : L ≤ U) : (piIccBox ι L U).Nonempty :=
  ⟨fun _ ↦ L, mem_piIccBox_iff.mpr fun _ ↦ ⟨le_rfl, hLU⟩⟩

/-- Every closed coordinate box `Metric.piIccBox ι L U` is closed in $\mathbb{R}^\iota$. -/
theorem isClosed_piIccBox (L U : ℝ) : IsClosed (piIccBox ι L U) := by
  rw [piIccBox_def]
  exact isClosed_set_pi fun _ _ ↦ isClosed_Icc

/-- Every closed coordinate box `Metric.piIccBox ι L U` is compact in $\mathbb{R}^\iota$. -/
theorem isCompact_piIccBox (L U : ℝ) : IsCompact (piIccBox ι L U) := by
  rw [piIccBox_def]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- If $0 < L$, then `Metric.piIccBox ι L U` is contained in `Metric.PosOrthant ι`. -/
theorem piIccBox_subset_posOrthant {L U : ℝ} (hL : 0 < L) :
    piIccBox ι L U ⊆ PosOrthant ι := by
  intro x hx i
  exact lt_of_lt_of_le hL ((mem_piIccBox_iff.mp hx) i).1

/-- Any two points in `Metric.piIccBox ι L U` (with $0 < L \le U$ and finite $\iota$) have
Thompson distance at most $\log(U / L)$. -/
theorem thompsonDist_le_log_div_of_mem_piIccBox [Finite ι] {L U : ℝ} (hL : 0 < L) (hLU : L ≤ U)
    {x z : ι → ℝ} (hx : x ∈ piIccBox ι L U) (hz : z ∈ piIccBox ι L U) :
    thompsonDist x z ≤ Real.log (U / L) := by
  have hx_pos : x ∈ PosOrthant ι := piIccBox_subset_posOrthant hL hx
  have hz_pos : z ∈ PosOrthant ι := piIccBox_subset_posOrthant hL hz
  have hU : 0 < U := lt_of_lt_of_le hL hLU
  have hr : 0 ≤ Real.log (U / L) := Real.log_nonneg ((one_le_div hL).mpr hLU)
  rw [thompsonDist_le_iff hx_pos hz_pos hr]
  intro i
  have hxi := (mem_piIccBox_iff.mp hx) i
  have hzi := (mem_piIccBox_iff.mp hz) i
  have hdiv_pos : 0 < x i / z i := div_pos (hx_pos i) (hz_pos i)
  have hlo : -Real.log (U / L) ≤ Real.log (x i / z i) := by
    rw [← Real.log_inv, inv_div]
    exact Real.log_le_log (div_pos hL hU) (div_le_div₀ (hx_pos i).le hxi.1 (hz_pos i) hzi.2)
  have hhi : Real.log (x i / z i) ≤ Real.log (U / L) :=
    Real.log_le_log hdiv_pos (div_le_div₀ hU.le hxi.2 hL hzi.1)
  exact abs_le.mpr ⟨hlo, hhi⟩

end PiIccBox

/-! ### Iterative Convergence and Eventually-Invariant Contractions -/

section IterativeConvergence

variable {ι : Type*}

/-- Iterative geometric convergence in the Thompson metric: for a self-map $P$ on a nonempty
closed subset $K \subseteq \mathrm{PosOrthant}(\iota)$ that contracts `Metric.thompsonDist` with
constant $c \in [0, 1)$, there is a unique fixed point $x^* \in K$, and for every $x_0 \in K$,
$P^n(x_0) \to x^*$ both in $\mathbb{R}^\iota$ and in `Metric.thompsonDist` with
$d_T(P^n(x_0), x^*) \le c^n d_T(x_0, x^*)$. -/
theorem tendsto_iterate_isFixedPt_of_thompson_contraction [Finite ι] {K : Set (ι → ℝ)}
    {P : (ι → ℝ) → (ι → ℝ)} {c : ℝ}
    (hK_nonempty : K.Nonempty) (hK_closed : IsClosed K) (hK_sub : K ⊆ PosOrthant ι)
    (hP_maps : MapsTo P K K) (hc : c ∈ Set.Ico (0 : ℝ) 1)
    (hcontract : ∀ x ∈ K, ∀ z ∈ K, thompsonDist (P x) (P z) ≤ c * thompsonDist x z) :
    ∃! x_star ∈ K, P x_star = x_star ∧
      (∀ y ∈ K, P y = y → y = x_star) ∧
      ∀ x₀ ∈ K,
        Tendsto (fun n ↦ P^[n] x₀) atTop (𝓝 x_star) ∧
        Tendsto (fun n ↦ thompsonDist (P^[n] x₀) x_star) atTop (𝓝 0) ∧
        ∀ n : ℕ, thompsonDist (P^[n] x₀) x_star ≤ c ^ n * thompsonDist x₀ x_star := by
  obtain ⟨x_star, ⟨hx_K, hx_fix⟩, hx_uniq⟩ :=
    existsUnique_isFixedPt_of_thompson_contraction hK_nonempty hK_closed hK_sub hP_maps hc hcontract
  have hx_pos : x_star ∈ PosOrthant ι := hK_sub hx_K
  have huniq_K : ∀ y ∈ K, P y = y → y = x_star := fun y hy_K hy_fix ↦
    hx_uniq y ⟨hy_K, hy_fix⟩
  have hconv : ∀ x₀ ∈ K,
      Tendsto (fun n ↦ P^[n] x₀) atTop (𝓝 x_star) ∧
      Tendsto (fun n ↦ thompsonDist (P^[n] x₀) x_star) atTop (𝓝 0) ∧
      ∀ n : ℕ, thompsonDist (P^[n] x₀) x_star ≤ c ^ n * thompsonDist x₀ x_star := by
    intro x₀ hx₀
    have hiter_mem : ∀ n : ℕ, P^[n] x₀ ∈ K := fun n ↦ hP_maps.iterate n hx₀
    have hbound : ∀ n : ℕ, thompsonDist (P^[n] x₀) x_star ≤ c ^ n * thompsonDist x₀ x_star := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        conv_lhs => rw [Function.iterate_succ_apply', ← hx_fix]
        calc
          thompsonDist (P (P^[n] x₀)) (P x_star)
              ≤ c * thompsonDist (P^[n] x₀) x_star :=
            hcontract (P^[n] x₀) (hiter_mem n) x_star hx_K
          _ ≤ c * (c ^ n * thompsonDist x₀ x_star) :=
            mul_le_mul_of_nonneg_left ih hc.1
          _ = c ^ (n + 1) * thompsonDist x₀ x_star := by ring
    have hpow : Tendsto (fun n : ℕ ↦ c ^ n * thompsonDist x₀ x_star) atTop (𝓝 0) := by
      simpa using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hc.1 hc.2).mul_const (thompsonDist x₀ x_star)
    have hdtend : Tendsto (fun n ↦ thompsonDist (P^[n] x₀) x_star) atTop (𝓝 0) :=
      squeeze_zero (fun n ↦ thompsonDist_nonneg (hK_sub (hiter_mem n)) hx_pos) hbound hpow
    have htend : Tendsto (fun n ↦ P^[n] x₀) atTop (𝓝 x_star) :=
      (tendsto_thompsonDist_zero_iff hx_pos).mpr
        ⟨Eventually.of_forall fun n ↦ hK_sub (hiter_mem n), hdtend⟩
    exact ⟨htend, hdtend, hbound⟩
  exact ⟨x_star, ⟨hx_K, hx_fix, huniq_K, hconv⟩, fun y ⟨hy_K, hy_fix, _⟩ ↦
    hx_uniq y ⟨hy_K, hy_fix⟩⟩

/-- Global fixed-point uniqueness and convergence for eventually-invariant Thompson contractions:
if $P$ preserves `Metric.PosOrthant ι`, contracts `Metric.thompsonDist` on a nonempty closed
invariant subset $K \subseteq \mathrm{PosOrthant}(\iota)$ with constant $c \in [0, 1)$, and
absorbs all of `Metric.PosOrthant ι` into $K$ in finitely many iterates
($P^m(\mathrm{PosOrthant}(\iota)) \subseteq K$ for some $m \in \mathbb{N}$), then $P$ admits a
unique fixed point $x^*$ in all of `Metric.PosOrthant ι` (lying in $K$), and for every
$x_0 \in \mathrm{PosOrthant}(\iota)$, $P^n(x_0) \to x^*$ both in $\mathbb{R}^\iota$ and in
`Metric.thompsonDist` with $d_T(P^n(x_0), x^*) \le c^{n - m} d_T(P^m(x_0), x^*)$ for all
$n \ge m$. -/
theorem existsUnique_isFixedPt_of_thompson_eventually_contraction [Finite ι] {K : Set (ι → ℝ)}
    {P : (ι → ℝ) → (ι → ℝ)} {c : ℝ}
    (hK_nonempty : K.Nonempty) (hK_closed : IsClosed K) (hK_sub : K ⊆ PosOrthant ι)
    (hP_maps : MapsTo P K K) (hc : c ∈ Set.Ico (0 : ℝ) 1)
    (hcontract : ∀ x ∈ K, ∀ z ∈ K, thompsonDist (P x) (P z) ≤ c * thompsonDist x z)
    (_hP_pos : MapsTo P (PosOrthant ι) (PosOrthant ι))
    (hP_absorb : ∃ m : ℕ, MapsTo (P^[m]) (PosOrthant ι) K) :
    ∃! x_star ∈ PosOrthant ι, P x_star = x_star ∧ x_star ∈ K ∧
      (∀ y ∈ PosOrthant ι, P y = y → y = x_star) ∧
      (∀ x₀ ∈ PosOrthant ι,
        Tendsto (fun n ↦ P^[n] x₀) atTop (𝓝 x_star) ∧
        Tendsto (fun n ↦ thompsonDist (P^[n] x₀) x_star) atTop (𝓝 0)) ∧
      (∀ m : ℕ, MapsTo (P^[m]) (PosOrthant ι) K → ∀ x₀ ∈ PosOrthant ι, ∀ n : ℕ, m ≤ n →
        thompsonDist (P^[n] x₀) x_star ≤ c ^ (n - m) * thompsonDist (P^[m] x₀) x_star) := by
  obtain ⟨x_star, ⟨hx_K, hx_fix, hx_uniq_K, hx_conv⟩, _⟩ :=
    tendsto_iterate_isFixedPt_of_thompson_contraction
      hK_nonempty hK_closed hK_sub hP_maps hc hcontract
  have hx_pos : x_star ∈ PosOrthant ι := hK_sub hx_K
  have huniq_pos : ∀ y ∈ PosOrthant ι, P y = y → y = x_star := by
    intro y hy_pos hy_fix
    obtain ⟨m, hm⟩ := hP_absorb
    have hy_iter : P^[m] y = y := Function.IsFixedPt.iterate hy_fix m
    have hy_K : y ∈ K := by
      have hm_y := hm hy_pos
      rwa [hy_iter] at hm_y
    exact hx_uniq_K y hy_K hy_fix
  have hbound_m : ∀ m : ℕ, MapsTo (P^[m]) (PosOrthant ι) K →
      ∀ x₀ ∈ PosOrthant ι, ∀ n : ℕ, m ≤ n →
        thompsonDist (P^[n] x₀) x_star ≤ c ^ (n - m) * thompsonDist (P^[m] x₀) x_star := by
    intro m hm x₀ hx₀ n hmn
    have hiter_eq : P^[n] x₀ = P^[n - m] (P^[m] x₀) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hmn]
    rw [hiter_eq]
    exact (hx_conv (P^[m] x₀) (hm hx₀)).2.2 (n - m)
  have hconv_pos : ∀ x₀ ∈ PosOrthant ι,
      Tendsto (fun n ↦ P^[n] x₀) atTop (𝓝 x_star) ∧
      Tendsto (fun n ↦ thompsonDist (P^[n] x₀) x_star) atTop (𝓝 0) := by
    intro x₀ hx₀
    obtain ⟨m, hm⟩ := hP_absorb
    obtain ⟨htend_m, hdtend_m, _⟩ := hx_conv (P^[m] x₀) (hm hx₀)
    have hshift1 : (fun n ↦ P^[n + m] x₀) = fun n ↦ P^[n] (P^[m] x₀) :=
      funext fun n ↦ Function.iterate_add_apply P n m x₀
    have htend : Tendsto (fun n ↦ P^[n] x₀) atTop (𝓝 x_star) :=
      (tendsto_add_atTop_iff_nat m).mp (hshift1 ▸ htend_m)
    have hshift2 :
        (fun n ↦ thompsonDist (P^[n + m] x₀) x_star) =
          fun n ↦ thompsonDist (P^[n] (P^[m] x₀)) x_star :=
      funext fun n ↦ congrArg (fun u ↦ thompsonDist u x_star) (Function.iterate_add_apply P n m x₀)
    have hdtend : Tendsto (fun n ↦ thompsonDist (P^[n] x₀) x_star) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat m).mp (hshift2 ▸ hdtend_m)
    exact ⟨htend, hdtend⟩
  exact ⟨x_star, ⟨hx_pos, hx_fix, hx_K, huniq_pos, hconv_pos, hbound_m⟩,
    fun y ⟨hy_pos, hy_fix, _⟩ ↦ huniq_pos y hy_pos hy_fix⟩

end IterativeConvergence

/-! ### Sum-Orthant Product Geometry and Coupled Alternating Maps -/

section SumOrthantProduct

variable {ι₁ ι₂ : Type*}

/-- Membership of `Sum.elim x₁ x₂` in `Metric.PosOrthant (ι₁ ⊕ ι₂)` is equivalent to
$x_1 \in \mathrm{PosOrthant}(\iota_1)$ and $x_2 \in \mathrm{PosOrthant}(\iota_2)$. -/
@[grind =]
theorem sumElim_mem_posOrthant_iff {x₁ : ι₁ → ℝ} {x₂ : ι₂ → ℝ} :
    Sum.elim x₁ x₂ ∈ PosOrthant (ι₁ ⊕ ι₂) ↔
      x₁ ∈ PosOrthant ι₁ ∧ x₂ ∈ PosOrthant ι₂ := by
  simp [mem_posOrthant_iff, Sum.forall]

/-- On a disjoint sum $\iota_1 \oplus \iota_2$ of finite index types, the Thompson distance between
`Sum.elim x₁ x₂` and `Sum.elim z₁ z₂` equals the maximum of the factor Thompson distances. -/
theorem thompsonDist_sumElim_eq_max [Finite ι₁] [Finite ι₂]
    {x₁ z₁ : ι₁ → ℝ} {x₂ z₂ : ι₂ → ℝ}
    (hx₁ : x₁ ∈ PosOrthant ι₁) (hz₁ : z₁ ∈ PosOrthant ι₁)
    (hx₂ : x₂ ∈ PosOrthant ι₂) (hz₂ : z₂ ∈ PosOrthant ι₂) :
    thompsonDist (Sum.elim x₁ x₂) (Sum.elim z₁ z₂) =
      max (thompsonDist x₁ z₁) (thompsonDist x₂ z₂) := by
  have hx : Sum.elim x₁ x₂ ∈ PosOrthant (ι₁ ⊕ ι₂) := sumElim_mem_posOrthant_iff.mpr ⟨hx₁, hx₂⟩
  have hz : Sum.elim z₁ z₂ ∈ PosOrthant (ι₁ ⊕ ι₂) := sumElim_mem_posOrthant_iff.mpr ⟨hz₁, hz₂⟩
  have hd₁ : 0 ≤ thompsonDist x₁ z₁ := thompsonDist_nonneg hx₁ hz₁
  have hd₂ : 0 ≤ thompsonDist x₂ z₂ := thompsonDist_nonneg hx₂ hz₂
  have hd : 0 ≤ max (thompsonDist x₁ z₁) (thompsonDist x₂ z₂) := le_trans hd₁ (le_max_left _ _)
  have hD : 0 ≤ thompsonDist (Sum.elim x₁ x₂) (Sum.elim z₁ z₂) := thompsonDist_nonneg hx hz
  refine le_antisymm ?_ ?_
  · rw [thompsonDist_le_iff hx hz hd]
    intro k
    rcases k with i | j
    · simp only [Sum.elim_inl]
      exact ((thompsonDist_le_iff hx₁ hz₁ hd₁).mp le_rfl i).trans (le_max_left _ _)
    · simp only [Sum.elim_inr]
      exact ((thompsonDist_le_iff hx₂ hz₂ hd₂).mp le_rfl j).trans (le_max_right _ _)
  · refine max_le ?_ ?_
    · rw [thompsonDist_le_iff hx₁ hz₁ hD]
      intro i
      simpa using (thompsonDist_le_iff hx hz hD).mp le_rfl (Sum.inl i)
    · rw [thompsonDist_le_iff hx₂ hz₂ hD]
      intro j
      simpa using (thompsonDist_le_iff hx hz hD).mp le_rfl (Sum.inr j)

/-- Product subset on $\iota_1 \oplus \iota_2 \to \mathbb{R}$ induced by subsets
$K_1 \subseteq \mathbb{R}^{\iota_1}$ and $K_2 \subseteq \mathbb{R}^{\iota_2}$. -/
def sumElimBox (K₁ : Set (ι₁ → ℝ)) (K₂ : Set (ι₂ → ℝ)) : Set (ι₁ ⊕ ι₂ → ℝ) :=
  {x | (fun i ↦ x (Sum.inl i)) ∈ K₁ ∧ (fun j ↦ x (Sum.inr j)) ∈ K₂}

lemma sumElimBox_def (K₁ : Set (ι₁ → ℝ)) (K₂ : Set (ι₂ → ℝ)) :
    sumElimBox K₁ K₂ = {x | (fun i ↦ x (Sum.inl i)) ∈ K₁ ∧ (fun j ↦ x (Sum.inr j)) ∈ K₂} :=
  rfl

@[simp, grind =]
lemma mem_sumElimBox_iff {K₁ : Set (ι₁ → ℝ)} {K₂ : Set (ι₂ → ℝ)} {x : ι₁ ⊕ ι₂ → ℝ} :
    x ∈ sumElimBox K₁ K₂ ↔
      (fun i ↦ x (Sum.inl i)) ∈ K₁ ∧ (fun j ↦ x (Sum.inr j)) ∈ K₂ :=
  Iff.rfl

/-- Membership of `Sum.elim x₁ x₂` in `Metric.sumElimBox K₁ K₂` is equivalent to
$x_1 \in K_1 \land x_2 \in K_2$. -/
theorem sumElim_mem_sumElimBox_iff {K₁ : Set (ι₁ → ℝ)} {K₂ : Set (ι₂ → ℝ)}
    {x₁ : ι₁ → ℝ} {x₂ : ι₂ → ℝ} :
    Sum.elim x₁ x₂ ∈ sumElimBox K₁ K₂ ↔ x₁ ∈ K₁ ∧ x₂ ∈ K₂ := by
  simp

/-- If $K_1$ and $K_2$ are nonempty, then `Metric.sumElimBox K₁ K₂` is nonempty. -/
theorem nonempty_sumElimBox {K₁ : Set (ι₁ → ℝ)} {K₂ : Set (ι₂ → ℝ)}
    (hK₁ : K₁.Nonempty) (hK₂ : K₂.Nonempty) :
    (sumElimBox K₁ K₂).Nonempty := by
  obtain ⟨x₁, hx₁⟩ := hK₁
  obtain ⟨x₂, hx₂⟩ := hK₂
  exact ⟨Sum.elim x₁ x₂, sumElim_mem_sumElimBox_iff.mpr ⟨hx₁, hx₂⟩⟩

/-- If $K_1$ and $K_2$ are closed, then `Metric.sumElimBox K₁ K₂` is closed in
$\mathbb{R}^{\iota_1 \oplus \iota_2}$. -/
theorem isClosed_sumElimBox {K₁ : Set (ι₁ → ℝ)} {K₂ : Set (ι₂ → ℝ)}
    (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂) :
    IsClosed (sumElimBox K₁ K₂) := by
  have heq : sumElimBox K₁ K₂ =
      ((fun x : ι₁ ⊕ ι₂ → ℝ ↦ fun i ↦ x (Sum.inl i)) ⁻¹' K₁) ∩
        ((fun x : ι₁ ⊕ ι₂ → ℝ ↦ fun j ↦ x (Sum.inr j)) ⁻¹' K₂) := rfl
  rw [heq]
  exact (hK₁.preimage (continuous_pi fun i ↦ continuous_apply (Sum.inl i))).inter
    (hK₂.preimage (continuous_pi fun j ↦ continuous_apply (Sum.inr j)))

/-- If $K_1 \subseteq \mathrm{PosOrthant}(\iota_1)$ and
$K_2 \subseteq \mathrm{PosOrthant}(\iota_2)$, then `Metric.sumElimBox K₁ K₂` is contained in
`Metric.PosOrthant (ι₁ ⊕ ι₂)`. -/
theorem sumElimBox_subset_posOrthant {K₁ : Set (ι₁ → ℝ)} {K₂ : Set (ι₂ → ℝ)}
    (hK₁ : K₁ ⊆ PosOrthant ι₁) (hK₂ : K₂ ⊆ PosOrthant ι₂) :
    sumElimBox K₁ K₂ ⊆ PosOrthant (ι₁ ⊕ ι₂) := by
  intro x hx k
  rcases k with i | j
  · exact hK₁ (mem_sumElimBox_iff.mp hx).1 i
  · exact hK₂ (mem_sumElimBox_iff.mp hx).2 j

/-- Coupled alternating (Gauss–Seidel) Thompson contraction principle on a product orthant box
`Metric.sumElimBox K₁ K₂`: if $F : \mathbb{R}^{\iota_2} \to \mathbb{R}^{\iota_1}$ maps $K_2$ into
$K_1$ with Thompson Lipschitz constant $c_1 \ge 0$, and
$G : \mathbb{R}^{\iota_1} \to \mathbb{R}^{\iota_2}$ maps $K_1$ into $K_2$ with Thompson Lipschitz
constant $c_2 \ge 0$ satisfying $c_1 < 1$ and $c_1 c_2 < 1$, then the alternating map
$z \mapsto \mathrm{elim}(F(z_{\mathrm{inr}}),\, G(F(z_{\mathrm{inr}})))$ is a
$\max(c_1, c_1 c_2)$-contraction on `Metric.sumElimBox K₁ K₂` and converges geometrically to a
unique coupled fixed point $(x^*, y^*) \in K_1 \times K_2$ with $F(y^*) = x^*$ and $G(x^*) = y^*$.
-/
theorem existsUnique_isFixedPt_sumElim_alternating [Finite ι₁] [Finite ι₂]
    {K₁ : Set (ι₁ → ℝ)} {K₂ : Set (ι₂ → ℝ)}
    (hK₁_ne : K₁.Nonempty) (hK₁_cl : IsClosed K₁) (hK₁_sub : K₁ ⊆ PosOrthant ι₁)
    (hK₂_ne : K₂.Nonempty) (hK₂_cl : IsClosed K₂) (hK₂_sub : K₂ ⊆ PosOrthant ι₂)
    {F : (ι₂ → ℝ) → (ι₁ → ℝ)} {G : (ι₁ → ℝ) → (ι₂ → ℝ)}
    (hF_maps : MapsTo F K₂ K₁) (hG_maps : MapsTo G K₁ K₂)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₁_lt : c₁ < 1) (hc₁₂_lt : c₁ * c₂ < 1)
    (hF_lip : ∀ y ∈ K₂, ∀ y' ∈ K₂, thompsonDist (F y) (F y') ≤ c₁ * thompsonDist y y')
    (hG_lip : ∀ x ∈ K₁, ∀ x' ∈ K₁, thompsonDist (G x) (G x') ≤ c₂ * thompsonDist x x') :
    let P : (ι₁ ⊕ ι₂ → ℝ) → (ι₁ ⊕ ι₂ → ℝ) :=
      fun z ↦ Sum.elim (F fun j ↦ z (Sum.inr j)) (G (F fun j ↦ z (Sum.inr j)))
    ∃! z_star ∈ sumElimBox K₁ K₂, P z_star = z_star ∧
      F (fun j ↦ z_star (Sum.inr j)) = (fun i ↦ z_star (Sum.inl i)) ∧
      G (fun i ↦ z_star (Sum.inl i)) = (fun j ↦ z_star (Sum.inr j)) ∧
      ∀ z₀ ∈ sumElimBox K₁ K₂,
        Tendsto (fun n ↦ P^[n] z₀) atTop (𝓝 z_star) ∧
        Tendsto (fun n ↦ thompsonDist (P^[n] z₀) z_star) atTop (𝓝 0) ∧
        ∀ n : ℕ, thompsonDist (P^[n] z₀) z_star ≤
          max c₁ (c₁ * c₂) ^ n * thompsonDist z₀ z_star := by
  intro P
  have hK_ne : (sumElimBox K₁ K₂).Nonempty := nonempty_sumElimBox hK₁_ne hK₂_ne
  have hK_cl : IsClosed (sumElimBox K₁ K₂) := isClosed_sumElimBox hK₁_cl hK₂_cl
  have hK_sub : sumElimBox K₁ K₂ ⊆ PosOrthant (ι₁ ⊕ ι₂) :=
    sumElimBox_subset_posOrthant hK₁_sub hK₂_sub
  have hP_maps : MapsTo P (sumElimBox K₁ K₂) (sumElimBox K₁ K₂) := by
    intro z hz
    have hy : (fun j ↦ z (Sum.inr j)) ∈ K₂ := (mem_sumElimBox_iff.mp hz).2
    have hFy : F (fun j ↦ z (Sum.inr j)) ∈ K₁ := hF_maps hy
    exact sumElim_mem_sumElimBox_iff.mpr ⟨hFy, hG_maps hFy⟩
  have hc_mem : max c₁ (c₁ * c₂) ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨le_trans hc₁ (le_max_left _ _), max_lt hc₁_lt hc₁₂_lt⟩
  have hcontract : ∀ z ∈ sumElimBox K₁ K₂, ∀ w ∈ sumElimBox K₁ K₂,
      thompsonDist (P z) (P w) ≤ max c₁ (c₁ * c₂) * thompsonDist z w := by
    intro z hz w hw
    set x₁ : ι₁ → ℝ := fun i ↦ z (Sum.inl i)
    set y₁ : ι₂ → ℝ := fun j ↦ z (Sum.inr j)
    set x₂ : ι₁ → ℝ := fun i ↦ w (Sum.inl i)
    set y₂ : ι₂ → ℝ := fun j ↦ w (Sum.inr j)
    have hz_eq : Sum.elim x₁ y₁ = z := funext fun k ↦ by rcases k with i | j <;> rfl
    have hw_eq : Sum.elim x₂ y₂ = w := funext fun k ↦ by rcases k with i | j <;> rfl
    have hx₁ : x₁ ∈ K₁ := (mem_sumElimBox_iff.mp hz).1
    have hy₁ : y₁ ∈ K₂ := (mem_sumElimBox_iff.mp hz).2
    have hx₂ : x₂ ∈ K₁ := (mem_sumElimBox_iff.mp hw).1
    have hy₂ : y₂ ∈ K₂ := (mem_sumElimBox_iff.mp hw).2
    have hFy₁ : F y₁ ∈ K₁ := hF_maps hy₁
    have hFy₂ : F y₂ ∈ K₁ := hF_maps hy₂
    have hGFy₁ : G (F y₁) ∈ K₂ := hG_maps hFy₁
    have hGFy₂ : G (F y₂) ∈ K₂ := hG_maps hFy₂
    have hdist_zw : thompsonDist z w = max (thompsonDist x₁ x₂) (thompsonDist y₁ y₂) := by
      rw [← hz_eq, ← hw_eq]
      exact thompsonDist_sumElim_eq_max
        (hK₁_sub hx₁) (hK₁_sub hx₂) (hK₂_sub hy₁) (hK₂_sub hy₂)
    have hdist_P : thompsonDist (P z) (P w) =
        max (thompsonDist (F y₁) (F y₂)) (thompsonDist (G (F y₁)) (G (F y₂))) :=
      thompsonDist_sumElim_eq_max
        (hK₁_sub hFy₁) (hK₁_sub hFy₂) (hK₂_sub hGFy₁) (hK₂_sub hGFy₂)
    have hdy_nonneg : 0 ≤ thompsonDist y₁ y₂ := thompsonDist_nonneg (hK₂_sub hy₁) (hK₂_sub hy₂)
    have h1 : thompsonDist (F y₁) (F y₂) ≤ max c₁ (c₁ * c₂) * thompsonDist z w := by
      calc
        thompsonDist (F y₁) (F y₂)
            ≤ c₁ * thompsonDist y₁ y₂ := hF_lip y₁ hy₁ y₂ hy₂
        _ ≤ max c₁ (c₁ * c₂) * thompsonDist y₁ y₂ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hdy_nonneg
        _ ≤ max c₁ (c₁ * c₂) * thompsonDist z w := by
          rw [hdist_zw]
          exact mul_le_mul_of_nonneg_left (le_max_right _ _) hc_mem.1
    have h2 : thompsonDist (G (F y₁)) (G (F y₂)) ≤ max c₁ (c₁ * c₂) * thompsonDist z w := by
      calc
        thompsonDist (G (F y₁)) (G (F y₂))
            ≤ c₂ * thompsonDist (F y₁) (F y₂) := hG_lip (F y₁) hFy₁ (F y₂) hFy₂
        _ ≤ c₂ * (c₁ * thompsonDist y₁ y₂) :=
          mul_le_mul_of_nonneg_left (hF_lip y₁ hy₁ y₂ hy₂) hc₂
        _ = (c₁ * c₂) * thompsonDist y₁ y₂ := by ring
        _ ≤ max c₁ (c₁ * c₂) * thompsonDist y₁ y₂ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hdy_nonneg
        _ ≤ max c₁ (c₁ * c₂) * thompsonDist z w := by
          rw [hdist_zw]
          exact mul_le_mul_of_nonneg_left (le_max_right _ _) hc_mem.1
    rw [hdist_P]
    exact max_le h1 h2
  obtain ⟨z_star, ⟨hz_mem, hz_fix, hz_uniq_K, hz_conv⟩, _⟩ :=
    tendsto_iterate_isFixedPt_of_thompson_contraction
      hK_ne hK_cl hK_sub hP_maps hc_mem hcontract
  have hF_eq : F (fun j ↦ z_star (Sum.inr j)) = (fun i ↦ z_star (Sum.inl i)) := by
    ext i
    have hi := congrFun hz_fix (Sum.inl i)
    simpa [P] using hi
  have hG_eq : G (fun i ↦ z_star (Sum.inl i)) = (fun j ↦ z_star (Sum.inr j)) := by
    ext j
    have hj := congrFun hz_fix (Sum.inr j)
    simpa [P, hF_eq] using hj
  exact ⟨z_star, ⟨hz_mem, hz_fix, hF_eq, hG_eq, hz_conv⟩,
    fun w ⟨hw_mem, hw_fix, _⟩ ↦ hz_uniq_K w hw_mem hw_fix⟩

end SumOrthantProduct

/-! ### Nontrivial Positive and Negative Witnesses on `Fin 2` -/

section Witnesses

private noncomputable def finTwoSwapRecip (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then 1 / (2 + x 1) else 1 / (2 + x 0)

private lemma finTwoSwapRecip_zero (x : Fin 2 → ℝ) :
    finTwoSwapRecip x 0 = 1 / (2 + x 1) :=
  rfl

private lemma finTwoSwapRecip_one (x : Fin 2 → ℝ) :
    finTwoSwapRecip x 1 = 1 / (2 + x 0) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)

private lemma finTwoSwapRecip_mem_posOrthant {x : Fin 2 → ℝ} (hx : x ∈ PosOrthant (Fin 2)) :
    finTwoSwapRecip x ∈ PosOrthant (Fin 2) := by
  intro i
  fin_cases i <;> dsimp
  · rw [finTwoSwapRecip_zero]
    exact one_div_pos.mpr (by linarith [hx 1])
  · rw [finTwoSwapRecip_one]
    exact one_div_pos.mpr (by linarith [hx 0])

private lemma finTwoSwapRecip_iterate_two_mem_box {x : Fin 2 → ℝ}
    (hx : x ∈ PosOrthant (Fin 2)) :
    finTwoSwapRecip^[2] x ∈ piIccBox (Fin 2) (1 / 3) (1 / 2) := by
  have h1_lt : ∀ j : Fin 2, finTwoSwapRecip x j < 1 / 2 := by
    intro j
    fin_cases j <;> dsimp
    · rw [finTwoSwapRecip_zero]
      exact (div_lt_div_iff₀ (by linarith [hx 1]) (by norm_num)).mpr (by linarith [hx 1])
    · rw [finTwoSwapRecip_one]
      exact (div_lt_div_iff₀ (by linarith [hx 0]) (by norm_num)).mpr (by linarith [hx 0])
  have h1_pos : finTwoSwapRecip x ∈ PosOrthant (Fin 2) := finTwoSwapRecip_mem_posOrthant hx
  have h1_lt0 : finTwoSwapRecip x 0 < 1 / 2 := h1_lt 0
  have h1_lt1 : finTwoSwapRecip x 1 < 1 / 2 := h1_lt 1
  have h1_pos0 : 0 < finTwoSwapRecip x 0 := h1_pos 0
  have h1_pos1 : 0 < finTwoSwapRecip x 1 := h1_pos 1
  rw [Function.iterate_succ_apply', Function.iterate_one, mem_piIccBox_iff]
  intro i
  fin_cases i <;> dsimp
  · rw [finTwoSwapRecip_zero]
    constructor
    · exact (div_le_div_iff₀ (by norm_num) (by linarith)).mpr (by linarith)
    · exact (div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
  · rw [finTwoSwapRecip_one]
    constructor
    · exact (div_le_div_iff₀ (by norm_num) (by linarith)).mpr (by linarith)
    · exact (div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)

private lemma abs_log_one_div_two_add_le {u v : ℝ} (hu_pos : 0 < u) (hv_pos : 0 < v)
    (hu_le : u ≤ 1 / 2) (hv_le : v ≤ 1 / 2) :
    |Real.log ((1 / (2 + u)) / (1 / (2 + v)))| ≤ (1 / 2 : ℝ) * |Real.log (u / v)| := by
  have hstep : ∀ a b : ℝ, 0 < a → a ≤ b → b ≤ 1 / 2 →
      Real.log ((2 + b) / (2 + a)) ≤ (1 / 2 : ℝ) * Real.log (b / a) := by
    intro a b ha hab hb
    have hpoly : a * (2 + b) ^ 2 ≤ b * (2 + a) ^ 2 := by
      have hdiff : b * (2 + a) ^ 2 - a * (2 + b) ^ 2 = (b - a) * (4 - a * b) := by ring
      have hab_nn : 0 ≤ b - a := sub_nonneg.mpr hab
      have hab_le : a * b ≤ 1 / 4 := by nlinarith
      nlinarith
    have hdiv_le : ((2 + b) / (2 + a)) ^ 2 ≤ b / a := by
      rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos (by linarith)) ha]
      linarith
    have hlog := Real.log_le_log (sq_pos_of_pos (div_pos (by linarith) (by linarith))) hdiv_le
    rw [Real.log_pow] at hlog
    norm_num at hlog
    linarith
  have heq_ratio : (1 / (2 + u)) / (1 / (2 + v)) = (2 + v) / (2 + u) := by
    field_simp
  rw [heq_ratio]
  rcases le_total u v with huv | hvu
  · have hpos_ratio : 1 ≤ (2 + v) / (2 + u) :=
      (one_le_div (by linarith)).mpr (by linarith)
    have hpos_uv : 1 ≤ v / u := (one_le_div hu_pos).mpr huv
    rw [abs_of_nonneg (Real.log_nonneg hpos_ratio)]
    have hlog_uv : |Real.log (u / v)| = Real.log (v / u) := by
      rw [← abs_neg, ← Real.log_inv, inv_div, abs_of_nonneg (Real.log_nonneg hpos_uv)]
    rw [hlog_uv]
    exact hstep u v hu_pos huv hv_le
  · have hle_one : (2 + v) / (2 + u) ≤ 1 :=
      (div_le_one (by linarith)).mpr (by linarith)
    have hpos_ratio : 0 < (2 + v) / (2 + u) := div_pos (by linarith) (by linarith)
    rw [abs_of_nonpos (Real.log_nonpos hpos_ratio.le hle_one), ← Real.log_inv, inv_div,
      abs_of_nonneg (Real.log_nonneg ((one_le_div hv_pos).mpr hvu))]
    exact hstep v u hv_pos hvu hu_le

/-- Positive witness on `Fin 2` for
`Metric.existsUnique_isFixedPt_of_thompson_eventually_contraction`: the map
$P(x_0, x_1) = \bigl(\frac{1}{2 + x_1}, \frac{1}{2 + x_0}\bigr)$ preserves
`Metric.PosOrthant (Fin 2)`, leaves $K = \mathrm{piIccBox}\;(\mathrm{Fin}\; 2)\;(1/3)\;(1/2)$
invariant, contracts `Metric.thompsonDist` on $K$ with constant $c = 1/2$, and absorbs all of
`Metric.PosOrthant (Fin 2)` into $K$ in $m = 2$ steps, hence converges globally on
`Metric.PosOrthant (Fin 2)` to a unique fixed point $x^* \in K$. -/
theorem existsUnique_isFixedPt_eventually_contraction_finTwo :
    let K : Set (Fin 2 → ℝ) := piIccBox (Fin 2) (1 / 3) (1 / 2)
    let P : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
      fun x i ↦ if i = 0 then 1 / (2 + x 1) else 1 / (2 + x 0)
    ∃! x_star ∈ PosOrthant (Fin 2), P x_star = x_star ∧ x_star ∈ K ∧
      ∀ x₀ ∈ PosOrthant (Fin 2),
        Tendsto (fun n ↦ P^[n] x₀) atTop (𝓝 x_star) ∧
        Tendsto (fun n ↦ thompsonDist (P^[n] x₀) x_star) atTop (𝓝 0) := by
  intro K P
  have hK_ne : K.Nonempty := nonempty_piIccBox (by norm_num)
  have hK_cl : IsClosed K := isClosed_piIccBox (1 / 3) (1 / 2)
  have hK_sub : K ⊆ PosOrthant (Fin 2) := piIccBox_subset_posOrthant (by norm_num)
  have hP_pos : MapsTo P (PosOrthant (Fin 2)) (PosOrthant (Fin 2)) :=
    fun _ hx ↦ finTwoSwapRecip_mem_posOrthant hx
  have hP_absorb : ∃ m : ℕ, MapsTo (P^[m]) (PosOrthant (Fin 2)) K :=
    ⟨2, fun _ hx ↦ finTwoSwapRecip_iterate_two_mem_box hx⟩
  have hP_maps : MapsTo P K K := by
    intro x hx
    have hx_pos : x ∈ PosOrthant (Fin 2) := hK_sub hx
    have hx0 := (mem_piIccBox_iff.mp hx) 0
    have hx1 := (mem_piIccBox_iff.mp hx) 1
    have hx_pos0 : 0 < x 0 := hx_pos 0
    have hx_pos1 : 0 < x 1 := hx_pos 1
    rw [mem_piIccBox_iff]
    intro i
    dsimp only [P]
    split_ifs
    · constructor
      · exact (div_le_div_iff₀ (by norm_num) (by linarith)).mpr (by linarith)
      · exact (div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
    · constructor
      · exact (div_le_div_iff₀ (by norm_num) (by linarith)).mpr (by linarith)
      · exact (div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
  have hcontract : ∀ x ∈ K, ∀ z ∈ K,
      thompsonDist (P x) (P z) ≤ (1 / 2 : ℝ) * thompsonDist x z := by
    intro x hx z hz
    have hx_pos := hK_sub hx
    have hz_pos := hK_sub hz
    have hPx_pos := hK_sub (hP_maps hx)
    have hPz_pos := hK_sub (hP_maps hz)
    have hr : 0 ≤ (1 / 2 : ℝ) * thompsonDist x z :=
      mul_nonneg (by norm_num) (thompsonDist_nonneg hx_pos hz_pos)
    rw [thompsonDist_le_iff hPx_pos hPz_pos hr]
    intro i
    have hxi := mem_piIccBox_iff.mp hx
    have hzi := mem_piIccBox_iff.mp hz
    have hdxz : 0 ≤ thompsonDist x z := thompsonDist_nonneg hx_pos hz_pos
    fin_cases i <;> dsimp
    · change |Real.log (finTwoSwapRecip x 0 / finTwoSwapRecip z 0)| ≤
        (1 / 2 : ℝ) * thompsonDist x z
      rw [finTwoSwapRecip_zero, finTwoSwapRecip_zero]
      calc
        |Real.log ((1 / (2 + x 1)) / (1 / (2 + z 1)))|
            ≤ (1 / 2 : ℝ) * |Real.log (x 1 / z 1)| :=
          abs_log_one_div_two_add_le (hx_pos 1) (hz_pos 1) (hxi 1).2 (hzi 1).2
        _ ≤ (1 / 2 : ℝ) * thompsonDist x z :=
          mul_le_mul_of_nonneg_left ((thompsonDist_le_iff hx_pos hz_pos hdxz).mp le_rfl 1)
            (by norm_num)
    · change |Real.log (finTwoSwapRecip x 1 / finTwoSwapRecip z 1)| ≤
        (1 / 2 : ℝ) * thompsonDist x z
      rw [finTwoSwapRecip_one, finTwoSwapRecip_one]
      calc
        |Real.log ((1 / (2 + x 0)) / (1 / (2 + z 0)))|
            ≤ (1 / 2 : ℝ) * |Real.log (x 0 / z 0)| :=
          abs_log_one_div_two_add_le (hx_pos 0) (hz_pos 0) (hxi 0).2 (hzi 0).2
        _ ≤ (1 / 2 : ℝ) * thompsonDist x z :=
          mul_le_mul_of_nonneg_left ((thompsonDist_le_iff hx_pos hz_pos hdxz).mp le_rfl 0)
            (by norm_num)
  obtain ⟨x_star, ⟨hx_pos, hx_fix, hx_K, huniq_pos, hconv_pos, _⟩, _⟩ :=
    existsUnique_isFixedPt_of_thompson_eventually_contraction
      hK_ne hK_cl hK_sub hP_maps ⟨by norm_num, by norm_num⟩ hcontract hP_pos hP_absorb
  exact ⟨x_star, ⟨hx_pos, hx_fix, hx_K, hconv_pos⟩,
    fun y ⟨hy_pos, hy_fix, _⟩ ↦ huniq_pos y hy_pos hy_fix⟩

/-- Negative witness on `Fin 2`: the map
$P(x_0, x_1) = \bigl(\frac{1}{2 + x_1}, \frac{1}{2 + x_0}\bigr)$ does NOT absorb
`Metric.PosOrthant (Fin 2)` into `piIccBox (Fin 2) (1 / 3) (1 / 2)` in $1$ step, and is NOT a
global $c$-contraction in `Metric.thompsonDist` on `Metric.PosOrthant (Fin 2)` for any
$c \in [0, 1)$. -/
theorem not_global_thompson_contraction_finTwo :
    let K : Set (Fin 2 → ℝ) := piIccBox (Fin 2) (1 / 3) (1 / 2)
    let P : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
      fun x i ↦ if i = 0 then 1 / (2 + x 1) else 1 / (2 + x 0)
    P (![10, 10] : Fin 2 → ℝ) ∉ K ∧
      ∀ c ∈ Set.Ico (0 : ℝ) 1,
        ¬ (∀ x ∈ PosOrthant (Fin 2), ∀ z ∈ PosOrthant (Fin 2),
          thompsonDist (P x) (P z) ≤ c * thompsonDist x z) := by
  intro K P
  refine ⟨?_, ?_⟩
  · intro hmem
    have h0 := (mem_piIccBox_iff.mp hmem) 0
    norm_num [P] at h0
  · intro c hc hglob
    let E : ℝ := Real.exp (c * Real.log 2)
    have hE_pos : 0 < E := Real.exp_pos _
    have hE_lt : E < 2 := by
      have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      calc
        E < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr (by nlinarith [hc.2])
        _ = 2 := Real.exp_log (by norm_num)
    let t : ℝ := 2 / (2 - E)
    have ht_pos : 0 < t := div_pos (by norm_num) (by linarith)
    let x : Fin 2 → ℝ := ![t, t]
    let z : Fin 2 → ℝ := ![2 * t, 2 * t]
    have hx_pos : x ∈ PosOrthant (Fin 2) := fun i ↦ by fin_cases i <;> exact ht_pos
    have hz_pos : z ∈ PosOrthant (Fin 2) := fun i ↦ by
      fin_cases i <;> exact mul_pos (by norm_num) ht_pos
    have hdxz : thompsonDist x z = Real.log 2 := by
      rw [thompsonDist_eq_sup'_abs_log hx_pos hz_pos]
      have hterm : ∀ i : Fin 2, |Real.log (x i / z i)| = Real.log 2 := by
        intro i
        have hdiv : x i / z i = 1 / 2 := by
          fin_cases i <;> dsimp [x, z] <;> field_simp
        rw [hdiv, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv, abs_neg,
          abs_of_nonneg (Real.log_nonneg (by norm_num))]
      refine le_antisymm
        (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ (hterm i).le)
        ((hterm 0).symm.le.trans (Finset.le_sup' (f := fun i : Fin 2 ↦ |Real.log (x i / z i)|)
          (Finset.mem_univ (0 : Fin 2))))
    have hPx_pos : P x ∈ PosOrthant (Fin 2) := finTwoSwapRecip_mem_posOrthant hx_pos
    have hPz_pos : P z ∈ PosOrthant (Fin 2) := finTwoSwapRecip_mem_posOrthant hz_pos
    have hratio_gt : E < (2 + 2 * t) / (2 + t) := by
      rw [lt_div_iff₀ (by linarith)]
      have ht_eq : t * (2 - E) = 2 := div_mul_cancel₀ 2 (by linarith)
      nlinarith
    have hlog_gt : c * Real.log 2 < Real.log ((2 + 2 * t) / (2 + t)) := by
      have h1 : Real.log E < Real.log ((2 + 2 * t) / (2 + t)) :=
        Real.log_lt_log hE_pos hratio_gt
      rwa [Real.log_exp] at h1
    have hdP_le : thompsonDist (P x) (P z) ≤ c * Real.log 2 := by
      rw [← hdxz]
      exact hglob x hx_pos z hz_pos
    have h0_le : |Real.log (P x 0 / P z 0)| ≤ thompsonDist (P x) (P z) :=
      (thompsonDist_le_iff hPx_pos hPz_pos (thompsonDist_nonneg hPx_pos hPz_pos)).mp le_rfl 0
    have hPx0_div : P x 0 / P z 0 = (2 + 2 * t) / (2 + t) := by
      dsimp [P, x, z]
      field_simp
    have hle_abs : Real.log ((2 + 2 * t) / (2 + t)) ≤ |Real.log (P x 0 / P z 0)| := by
      rw [hPx0_div]
      exact le_abs_self _
    linarith

/-- Concrete product-orthant witness on `Fin 2 ⊕ Fin 2`: `Metric.thompsonDist_sumElim_eq_max`
evaluates the Thompson distance on `Sum.elim ![1, Real.exp 1] ![Real.exp 2, 1]` against `1` to $2$.
-/
theorem thompsonDist_sumElim_finTwo_witness :
    let x₁ : Fin 2 → ℝ := ![1, Real.exp 1]
    let x₂ : Fin 2 → ℝ := ![Real.exp 2, 1]
    Sum.elim x₁ x₂ ∈
        sumElimBox (piIccBox (Fin 2) 1 (Real.exp 2)) (piIccBox (Fin 2) 1 (Real.exp 2)) ∧
      thompsonDist (Sum.elim x₁ x₂) (Sum.elim (1 : Fin 2 → ℝ) (1 : Fin 2 → ℝ)) = 2 := by
  intro x₁ x₂
  have h1_le_e1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have he1_le_e2 : Real.exp 1 ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
  have h1_le_e2 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have hx₁_box : x₁ ∈ piIccBox (Fin 2) 1 (Real.exp 2) := by
    rw [mem_piIccBox_iff]
    intro i
    fin_cases i
    · exact ⟨le_rfl, h1_le_e2⟩
    · exact ⟨h1_le_e1, he1_le_e2⟩
  have hx₂_box : x₂ ∈ piIccBox (Fin 2) 1 (Real.exp 2) := by
    rw [mem_piIccBox_iff]
    intro i
    fin_cases i
    · exact ⟨h1_le_e2, le_rfl⟩
    · exact ⟨le_rfl, h1_le_e2⟩
  refine ⟨sumElim_mem_sumElimBox_iff.mpr ⟨hx₁_box, hx₂_box⟩, ?_⟩
  have hx₁_pos : x₁ ∈ PosOrthant (Fin 2) :=
    piIccBox_subset_posOrthant zero_lt_one hx₁_box
  have hx₂_pos : x₂ ∈ PosOrthant (Fin 2) :=
    piIccBox_subset_posOrthant zero_lt_one hx₂_box
  rw [thompsonDist_sumElim_eq_max hx₁_pos one_mem_posOrthant hx₂_pos one_mem_posOrthant]
  have hd₁ : thompsonDist x₁ (1 : Fin 2 → ℝ) = 1 := by
    have h1_eq : (1 : Fin 2 → ℝ) = ![1, 1] := funext fun i ↦ by fin_cases i <;> rfl
    rw [h1_eq]
    exact thompsonDist_one_exp_one_finTwo.2.2
  have hd₂ : thompsonDist x₂ (1 : Fin 2 → ℝ) = 2 := by
    rw [thompsonDist_eq_sup'_abs_log hx₂_pos one_mem_posOrthant]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
      fin_cases i <;> simp [x₂, Real.log_exp]
    · have h0 :
          (2 : ℝ) ≤
            Finset.univ.sup' Finset.univ_nonempty
              (fun i : Fin 2 ↦ |Real.log (x₂ i / (1 : Fin 2 → ℝ) i)|) := by
        have hle := Finset.le_sup'
          (f := fun i : Fin 2 ↦ |Real.log (x₂ i / (1 : Fin 2 → ℝ) i)|)
          (Finset.mem_univ (0 : Fin 2))
        have heq : |Real.log (x₂ 0 / (1 : Fin 2 → ℝ) 0)| = 2 := by simp [x₂, Real.log_exp]
        rwa [heq] at hle
      exact h0
  rw [hd₁, hd₂]
  norm_num

end Witnesses

end Metric

end
