module

public import PaperLib.Analysis.Fourier.VilenkinSystem.Characters

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Vilenkin Filtrations, Martingales, Hardy Spaces, and Simple $p$-Atoms

This module develops discrete-time martingales and Hardy spaces on Vilenkin groups
$G_m = \prod_{k=0}^\infty \mathbb{Z}/m_k\mathbb{Z}$, following Weisz (1994, 2002). Since
$D_{M_n} = M_n \mathbf{1}_{I_n(0)}$, conditional expectations $E_n f$ with respect to
$\mathcal{F}_n = \sigma(\{I_n(x) : x \in G_m\})$ coincide with $S_{M_n} f$. We establish coset
constancy and regularity of $\mathcal{F}_n$-measurable maps, conditional expectation identities,
martingale Fourier stabilization, $L^2$/$L^\infty$ representation of bounded martingales, maximal
functions and Hardy spaces $H_p(G_m)$, and Fourier vanishing and $H_p$ bounds for simple $p$-atoms.

## Main declarations

* `PaperLib.VilenkinSystem.vilenkinPrefix`, `PaperLib.VilenkinSystem.vilenkinCosetRep`,
  `PaperLib.VilenkinSystem.vilenkinFiltration`: finite prefixes, coset representatives, and
  filtration $(\mathcal{F}_n)_{n \in \mathbb{N}}$, with coset constancy and automatic regularity.
* `PaperLib.VilenkinSystem.vilenkinCondExp`: conditional expectation $E_n f$, $E_n f = S_{M_n} f$
  (`PaperLib.VilenkinSystem.vilenkinCondExp_eq_vilenkinPartialSum_vilenkinModulus`), set-integral
  and tower identities, indicator pull-out, and $L^1$/$L^\infty$ contraction bounds.
* `PaperLib.VilenkinSystem.VilenkinMartingale`, `PaperLib.VilenkinSystem.IsVilenkinMartingale`,
  `PaperLib.VilenkinSystem.vilenkinMartingaleFourierCoeff`,
  `PaperLib.VilenkinSystem.vilenkinMartingalePartialSum`: martingales, regular martingales
  (`PaperLib.VilenkinSystem.VilenkinMartingale.ofIntegrable`), Fourier stabilization, and
  $L^2$/$L^\infty$ representation.
* `PaperLib.VilenkinSystem.vilenkinMaximal`, `PaperLib.VilenkinSystem.vilenkinHardyENorm`,
  `PaperLib.VilenkinSystem.vilenkinHardyNorm`, `PaperLib.VilenkinSystem.MemMartingaleHp`,
  `PaperLib.VilenkinSystem.IsZeroMeanSimpleAtomOn`,
  `PaperLib.VilenkinSystem.IsZeroMeanSimpleAtom`, `PaperLib.VilenkinSystem.IsSimpleAtom`: maximal
  function $f^*$, Hardy spaces $H_p(G_m)$, $p$-subadditivity, simple $p$-atom Fourier vanishing
  (sharp at $M_N + 1$), and $\|a\|_{H_p(G_m)} \le 1$.

## References

* George Tephnadze, *A note on the Vilenkin-Fourier coefficients*, arXiv:1410.7075 (2014)
  (source licensed under CC-PDDC).
-/

open scoped ENNReal Topology InnerProductSpace

namespace PaperLib.VilenkinSystem

open MeasureTheory

public section

/-! ### Finite Coordinate Prefixes, Coset Partition, and Vilenkin Filtration -/

/-- The length-`n` coordinate prefix `(x 0, ..., x (n - 1))` of `x ∈ VilenkinGroup m`. -/
def vilenkinPrefix (m : ℕ → ℕ) (n : ℕ) (x : VilenkinGroup m) : ∀ k : Fin n, ZMod (m k) :=
  fun k : Fin n ↦ x k
theorem vilenkinPrefix_def (m : ℕ → ℕ) (n : ℕ) (x : VilenkinGroup m) :
    vilenkinPrefix m n x = fun k : Fin n ↦ x k := by rfl
@[simp, grind =] theorem vilenkinPrefix_apply (m : ℕ → ℕ) (n : ℕ) (x : VilenkinGroup m)
    (k : Fin n) : vilenkinPrefix m n x k = x k := by rfl

/-- Canonical coset representative extending `p : ∀ k : Fin n, ZMod (m k)` by `0` for `k ≥ n`. -/
def vilenkinCosetRep (m : ℕ → ℕ) {n : ℕ} (p : ∀ k : Fin n, ZMod (m k)) : VilenkinGroup m :=
  fun k ↦ if hk : k < n then p ⟨k, hk⟩ else 0
theorem vilenkinCosetRep_def (m : ℕ → ℕ) {n : ℕ} (p : ∀ k : Fin n, ZMod (m k)) :
    vilenkinCosetRep m p = fun k ↦ if hk : k < n then p ⟨k, hk⟩ else 0 := by rfl

/-- The $n$-th Vilenkin $\sigma$-algebra $\mathcal{F}_n = \sigma(\{I_n(x) : x \in G_m\})$. -/
@[instance_reducible]
def vilenkinFiltration (m : ℕ → ℕ) (n : ℕ) : MeasurableSpace (VilenkinGroup m) :=
  MeasurableSpace.generateFrom {s | ∃ x : VilenkinGroup m, s = vilenkinInterval m n x}
theorem vilenkinFiltration_def (m : ℕ → ℕ) (n : ℕ) : vilenkinFiltration m n =
    MeasurableSpace.generateFrom {s | ∃ x : VilenkinGroup m, s = vilenkinInterval m n x} := by rfl

section FiltrationAndCosets
variable {m : ℕ → ℕ}

/-- Projection onto the first `n` coordinates `vilenkinPrefix m n` is continuous. -/
@[fun_prop] theorem continuous_vilenkinPrefix (m : ℕ → ℕ) (n : ℕ) :
    Continuous (vilenkinPrefix m n) := continuous_pi fun k ↦ continuous_apply (k : ℕ)
/-- Projection onto the first `n` coordinates `vilenkinPrefix m n` is Borel measurable. -/
@[fun_prop] theorem measurable_vilenkinPrefix (m : ℕ → ℕ) (n : ℕ) :
    Measurable (vilenkinPrefix m n) := Measurable.of_eval fun k ↦ measurable_pi_apply (k : ℕ)
/-- Membership in $I_n(x)$ is equality of length-$n$ prefixes. -/
theorem mem_vilenkinInterval_iff_vilenkinPrefix_eq {n : ℕ} {x y : VilenkinGroup m} :
    y ∈ vilenkinInterval m n x ↔ vilenkinPrefix m n y = vilenkinPrefix m n x := by
  rw [mem_vilenkinInterval, funext_iff]; exact ⟨fun h k ↦ h k.val k.isLt, fun h k hk ↦ h ⟨k, hk⟩⟩

@[simp, grind =] theorem vilenkinCosetRep_apply_of_lt {n k : ℕ} (p : ∀ j : Fin n, ZMod (m j))
    (hk : k < n) : vilenkinCosetRep m p k = p ⟨k, hk⟩ := by simp [vilenkinCosetRep_def, hk]
@[simp, grind =] theorem vilenkinCosetRep_apply_of_ge {n k : ℕ} (p : ∀ j : Fin n, ZMod (m j))
    (hk : n ≤ k) : vilenkinCosetRep m p k = 0 := by simp [vilenkinCosetRep_def, Nat.not_lt.2 hk]
@[simp, grind =] theorem vilenkinPrefix_vilenkinCosetRep (m : ℕ → ℕ) {n : ℕ}
    (p : ∀ k : Fin n, ZMod (m k)) : vilenkinPrefix m n (vilenkinCosetRep m p) = p := by
  ext k; simp [k.isLt]

private lemma mem_vilenkinInterval_vilenkinCosetRep_self (n : ℕ) (x : VilenkinGroup m) :
    x ∈ vilenkinInterval m n (vilenkinCosetRep m (vilenkinPrefix m n x)) :=
  mem_vilenkinInterval_iff_vilenkinPrefix_eq.2 (vilenkinPrefix_vilenkinCosetRep m _).symm
/-- The order-$n$ interval around `vilenkinCosetRep m (vilenkinPrefix m n x)` equals $I_n(x)$. -/
theorem vilenkinInterval_vilenkinCosetRep_vilenkinPrefix (n : ℕ) (x : VilenkinGroup m) :
    vilenkinInterval m n (vilenkinCosetRep m (vilenkinPrefix m n x)) = vilenkinInterval m n x :=
  (vilenkinInterval_eq_of_mem (mem_vilenkinInterval_vilenkinCosetRep_self n x)).symm
/-- There are $M_n$ distinct length-$n$ coordinate prefixes in a Vilenkin group. -/
theorem card_vilenkinPrefix [IsVilenkinSeq m] (n : ℕ) :
    Fintype.card (∀ k : Fin n, ZMod (m k)) = vilenkinModulus m n := by
  rw [Fintype.card_pi, vilenkinModulus_eq_prod_range]; simp [Fin.prod_univ_eq_prod_range]
/-- The $M_n$ Vilenkin intervals indexed by canonical coset representatives cover $G_m$. -/
theorem iUnion_vilenkinInterval_vilenkinCosetRep (n : ℕ) :
    (⋃ p : ∀ k : Fin n, ZMod (m k), vilenkinInterval m n (vilenkinCosetRep m p)) = Set.univ := by
  ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨vilenkinPrefix m n x, mem_vilenkinInterval_vilenkinCosetRep_self n x⟩
/-- Distinct length-$n$ prefixes determine disjoint order-$n$ Vilenkin intervals. -/
theorem pairwiseDisjoint_vilenkinInterval_vilenkinCosetRep (n : ℕ) :
    Pairwise (Function.onFun Disjoint
      fun p : ∀ k : Fin n, ZMod (m k) ↦ vilenkinInterval m n (vilenkinCosetRep m p)) := by
  intro p q hpq; rw [Function.onFun, Set.disjoint_left]; intro x hxp hxq
  rw [mem_vilenkinInterval_iff_vilenkinPrefix_eq, vilenkinPrefix_vilenkinCosetRep] at hxp hxq
  exact hpq (hxp.symm.trans hxq)

/-- Every order-$n$ Vilenkin interval $I_n(x)$ is $\mathcal{F}_n$-measurable. -/
theorem measurableSet_vilenkinInterval_filtration (n : ℕ) (x : VilenkinGroup m) :
    MeasurableSet[vilenkinFiltration m n] (vilenkinInterval m n x) :=
  MeasurableSpace.measurableSet_generateFrom ⟨x, rfl⟩
/-- Every order-$n$ zero interval $I_n(0)$ is $\mathcal{F}_n$-measurable. -/
theorem measurableSet_vilenkinZeroInterval_filtration (n : ℕ) :
    MeasurableSet[vilenkinFiltration m n] (vilenkinZeroInterval m n) := by
  rw [vilenkinZeroInterval_def]; exact measurableSet_vilenkinInterval_filtration n 0
/-- Every filtration level $\mathcal{F}_n$ is contained in the Borel $\sigma$-algebra on $G_m$. -/
theorem vilenkinFiltration_le (m : ℕ → ℕ) (n : ℕ) :
    vilenkinFiltration m n ≤ (inferInstance : MeasurableSpace (VilenkinGroup m)) :=
  MeasurableSpace.generateFrom_le fun _ ⟨x, hs⟩ ↦ hs ▸ measurableSet_vilenkinInterval n x
@[simp] theorem vilenkinFiltration_zero (m : ℕ → ℕ) : vilenkinFiltration m 0 = ⊥ :=
  le_antisymm (MeasurableSpace.generateFrom_le fun s ⟨x, hs⟩ ↦ by
    rw [hs, vilenkinInterval_zero]; exact @MeasurableSet.univ _ ⊥) bot_le

/-- Identification of $\mathcal{F}_n$ as `MeasurableSpace.comap (vilenkinPrefix m n) ⊤`. -/
theorem vilenkinFiltration_eq_comap_vilenkinPrefix [IsVilenkinSeq m] (n : ℕ) :
    vilenkinFiltration m n = MeasurableSpace.comap (vilenkinPrefix m n) ⊤ := by
  refine le_antisymm (MeasurableSpace.generateFrom_le fun s ⟨x, hs⟩ ↦
    ⟨{vilenkinPrefix m n x}, trivial, by ext y; rw [Set.mem_preimage, Set.mem_singleton_iff, hs,
      mem_vilenkinInterval_iff_vilenkinPrefix_eq]⟩) fun _ ⟨B, _, hB⟩ ↦ ?_
  have hpre : vilenkinPrefix m n ⁻¹' B = ⋃ p ∈ B, vilenkinInterval m n (vilenkinCosetRep m p) := by
    ext y; simp only [Set.mem_preimage, Set.mem_iUnion, exists_prop,
      mem_vilenkinInterval_iff_vilenkinPrefix_eq, vilenkinPrefix_vilenkinCosetRep]
    exact ⟨fun hy ↦ ⟨_, hy, rfl⟩, fun ⟨_, hp, hyp⟩ ↦ hyp ▸ hp⟩
  rw [← hB, hpre]; exact MeasurableSet.biUnion (Set.to_countable B) fun p _ ↦
    measurableSet_vilenkinInterval_filtration n (vilenkinCosetRep m p)

/-- The Vilenkin filtration $n \mapsto \mathcal{F}_n$ is monotone. -/
theorem vilenkinFiltration_mono [IsVilenkinSeq m] : Monotone (vilenkinFiltration m) := by
  intro n₁ n₂ h
  rw [vilenkinFiltration_eq_comap_vilenkinPrefix, vilenkinFiltration_eq_comap_vilenkinPrefix,
    show vilenkinPrefix m n₁ =
      (fun (p : ∀ k : Fin n₂, ZMod (m k)) (j : Fin n₁) ↦ p ⟨j.val, j.isLt.trans_le h⟩) ∘
        vilenkinPrefix m n₂ from rfl, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono le_top

/-- The join $\bigvee_{n=0}^\infty \mathcal{F}_n$ equals the Borel $\sigma$-algebra on $G_m$. -/
theorem iSup_vilenkinFiltration [IsVilenkinSeq m] :
    (⨆ n, vilenkinFiltration m n) = (inferInstance : MeasurableSpace (VilenkinGroup m)) := by
  refine le_antisymm (iSup_le (vilenkinFiltration_le m)) (iSup_le fun k ↦ le_iSup_of_le (k + 1) ?_)
  rw [vilenkinFiltration_eq_comap_vilenkinPrefix]
  refine (MeasurableSpace.comap_mono le_top).trans ?_
  rw [show (fun x : VilenkinGroup m ↦ x k) =
    (fun p : ∀ j : Fin (k + 1), ZMod (m j) ↦ p ⟨k, Nat.lt_succ_self k⟩) ∘
      vilenkinPrefix m (k + 1) from rfl, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono le_top

/-- Coset saturation: $A \in \mathcal{F}_n$ iff $x \in A \implies I_n(x) \subseteq A$. -/
theorem measurableSet_vilenkinFiltration_iff [IsVilenkinSeq m] {n : ℕ}
    {A : Set (VilenkinGroup m)} :
    MeasurableSet[vilenkinFiltration m n] A ↔ ∀ x, x ∈ A → vilenkinInterval m n x ⊆ A := by
  rw [vilenkinFiltration_eq_comap_vilenkinPrefix]; refine ⟨?_, fun hA ↦ ?_⟩
  · rintro ⟨B, -, rfl⟩ x hx y hy; simpa [mem_vilenkinInterval_iff_vilenkinPrefix_eq.1 hy] using hx
  · refine ⟨vilenkinPrefix m n '' A, trivial,
      Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)⟩
    rintro y ⟨x, hx, hxy⟩; exact hA x hx (mem_vilenkinInterval_iff_vilenkinPrefix_eq.2 hxy.symm)

/-- Finite-coset-union characterization of $\mathcal{F}_n$-measurable sets. -/
theorem measurableSet_vilenkinFiltration_iff_exists_finset [IsVilenkinSeq m] {n : ℕ}
    {A : Set (VilenkinGroup m)} : MeasurableSet[vilenkinFiltration m n] A ↔
      ∃ S : Finset (∀ k : Fin n, ZMod (m k)),
        A = ⋃ p ∈ S, vilenkinInterval m n (vilenkinCosetRep m p) := by
  rw [measurableSet_vilenkinFiltration_iff]; constructor
  · intro hA; classical
    refine ⟨Finset.univ.filter fun p ↦ vilenkinCosetRep m p ∈ A, Set.Subset.antisymm ?_ ?_⟩
    · intro x hx
      have hrep : vilenkinCosetRep m (vilenkinPrefix m n x) ∈ A := hA x hx <| by
        rw [← vilenkinInterval_vilenkinCosetRep_vilenkinPrefix]; exact self_mem_vilenkinInterval n _
      exact Set.mem_biUnion (Finset.mem_filter.2 ⟨Finset.mem_univ _, hrep⟩)
        (mem_vilenkinInterval_vilenkinCosetRep_self n x)
    · exact Set.iUnion₂_subset fun p hp ↦ hA _ (Finset.mem_filter.1 hp).2
  · rintro ⟨S, rfl⟩ x hx y hy; obtain ⟨p, hpS, hxp⟩ := Set.mem_iUnion₂.1 hx
    exact Set.mem_biUnion hpS (by rwa [← vilenkinInterval_eq_of_mem hxp])

/-- Coset constancy: $g$ is $\mathcal{F}_n$-measurable iff $g$ is constant on each $I_n(x)$. -/
theorem measurable_vilenkinFiltration_iff [IsVilenkinSeq m] {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] {n : ℕ} {g : VilenkinGroup m → E} :
    Measurable[vilenkinFiltration m n] g ↔ ∀ x y, y ∈ vilenkinInterval m n x → g y = g x := by
  refine ⟨fun hg x y hy ↦ measurableSet_vilenkinFiltration_iff.1
    (hg (measurableSet_singleton (g x))) x rfl hy, fun hconst ↦ ?_⟩
  rw [vilenkinFiltration_eq_comap_vilenkinPrefix,
    show g = (fun p ↦ g (vilenkinCosetRep m p)) ∘ vilenkinPrefix m n from
      funext fun x ↦ hconst _ x (mem_vilenkinInterval_vilenkinCosetRep_self n x)]
  exact @Measurable.comp _ _ _ (MeasurableSpace.comap (vilenkinPrefix m n) ⊤) ⊤ _ _ _
    (fun _ _ ↦ trivial) (comap_measurable (vilenkinPrefix m n))

/-- Finite coset-indicator expansion of any $\mathcal{F}_n$-measurable function. -/
theorem eq_sum_indicator_of_measurable_vilenkinFiltration [IsVilenkinSeq m] {E : Type*}
    [AddCommMonoid E] [MeasurableSpace E] [MeasurableSingletonClass E] {n : ℕ}
    {g : VilenkinGroup m → E} (hg : Measurable[vilenkinFiltration m n] g) (x : VilenkinGroup m) :
    g x = ∑ p : ∀ k : Fin n, ZMod (m k),
      (vilenkinInterval m n (vilenkinCosetRep m p)).indicator
        (fun _ ↦ g (vilenkinCosetRep m p)) x := by
  rw [Finset.sum_eq_single (vilenkinPrefix m n x)]
  · rw [Set.indicator_of_mem (mem_vilenkinInterval_vilenkinCosetRep_self n x)]
    exact measurable_vilenkinFiltration_iff.1 hg _ x
      (mem_vilenkinInterval_vilenkinCosetRep_self n x)
  · intro p _ hp; exact Set.indicator_of_notMem (by
      rw [mem_vilenkinInterval_iff_vilenkinPrefix_eq, vilenkinPrefix_vilenkinCosetRep]
      exact hp.symm) _
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Every $\mathcal{F}_n$-measurable map into a `MeasurableSingletonClass` space is continuous. -/
theorem continuous_of_measurable_vilenkinFiltration [IsVilenkinSeq m] {E : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [MeasurableSingletonClass E] {n : ℕ}
    {g : VilenkinGroup m → E} (hg : Measurable[vilenkinFiltration m n] g) : Continuous g := by
  rw [show g = (fun p ↦ g (vilenkinCosetRep m p)) ∘ vilenkinPrefix m n from
    funext fun x ↦ measurable_vilenkinFiltration_iff.1 hg _ x
      (mem_vilenkinInterval_vilenkinCosetRep_self n x)]
  exact continuous_of_discreteTopology.comp (continuous_vilenkinPrefix m n)
/-- Every $\mathcal{F}_n$-measurable function is Borel measurable on `VilenkinGroup m`. -/
theorem measurable_of_measurable_vilenkinFiltration {E : Type*} [MeasurableSpace E] {n : ℕ}
    {g : VilenkinGroup m → E} (hg : Measurable[vilenkinFiltration m n] g) : Measurable g :=
  hg.mono (vilenkinFiltration_le m n) le_rfl
/-- Every $\mathcal{F}_n$-measurable function $g : G_m \to \mathbb{C}$ is uniformly bounded. -/
theorem exists_norm_le_of_measurable_vilenkinFiltration [IsVilenkinSeq m] {n : ℕ}
    {g : VilenkinGroup m → ℂ} (hg : Measurable[vilenkinFiltration m n] g) :
    ∃ C ≥ 0, ∀ x, ‖g x‖ ≤ C := by
  let p₀ : ∀ k : Fin n, ZMod (m k) := 0
  let φ : (∀ k : Fin n, ZMod (m k)) → ℝ := fun p ↦ ‖g (vilenkinCosetRep m p)‖
  refine ⟨Finset.univ.sup' Finset.univ_nonempty φ,
    (norm_nonneg (g (vilenkinCosetRep m p₀))).trans (Finset.le_sup' φ (Finset.mem_univ p₀)),
    fun x ↦ ?_⟩
  rw [measurable_vilenkinFiltration_iff.1 hg _ x (mem_vilenkinInterval_vilenkinCosetRep_self n x)]
  exact Finset.le_sup' φ (Finset.mem_univ _)
/-- Every $\mathcal{F}_n$-measurable function $g : G_m \to \mathbb{C}$ lies in $L^q(G_m, \mu_m)$. -/
theorem memLp_of_measurable_vilenkinFiltration [IsVilenkinSeq m] {n : ℕ}
    {g : VilenkinGroup m → ℂ} (hg : Measurable[vilenkinFiltration m n] g) (q : ℝ≥0∞) :
    MemLp g q (vilenkinMeasure m) := by
  obtain ⟨C, -, hC⟩ := exists_norm_le_of_measurable_vilenkinFiltration hg
  exact MemLp.of_bound (measurable_of_measurable_vilenkinFiltration hg).aestronglyMeasurable C
    (Filter.Eventually.of_forall hC)
/-- Every $\mathcal{F}_n$-measurable function $g : G_m \to \mathbb{C}$ is Haar integrable. -/
theorem integrable_of_measurable_vilenkinFiltration [IsVilenkinSeq m] {n : ℕ}
    {g : VilenkinGroup m → ℂ} (hg : Measurable[vilenkinFiltration m n] g) :
    Integrable g (vilenkinMeasure m) :=
  memLp_one_iff_integrable.1 (memLp_of_measurable_vilenkinFiltration hg 1)
/-- Two $\mathcal{F}_n$-measurable functions agree $\mu_m$-a.e. iff they agree everywhere. -/
theorem ae_eq_iff_eq_of_measurable_vilenkinFiltration [IsVilenkinSeq m] {E : Type*}
    [MeasurableSpace E] [MeasurableSingletonClass E] {n : ℕ} {g h : VilenkinGroup m → E}
    (hg : Measurable[vilenkinFiltration m n] g) (hh : Measurable[vilenkinFiltration m n] h) :
    g =ᵐ[vilenkinMeasure m] h ↔ g = h := by
  refine ⟨fun hae ↦ funext fun x ↦ ?_, fun heq ↦ heq ▸ Filter.EventuallyEq.rfl⟩
  by_contra hne
  refine vilenkinMeasure_vilenkinInterval_ne_zero n x (measure_mono_null (fun y hy ↦ ?_)
    (ae_iff.1 hae))
  rw [Set.mem_ofPred_eq, measurable_vilenkinFiltration_iff.1 hg x y hy,
    measurable_vilenkinFiltration_iff.1 hh x y hy]; exact hne
/-- Whenever $i < M_n$, the Vilenkin character $\psi_i$ is $\mathcal{F}_n$-measurable. -/
theorem measurable_vilenkinChar_filtration [IsVilenkinSeq m] {i n : ℕ}
    (hi : i < vilenkinModulus m n) : Measurable[vilenkinFiltration m n] (vilenkinChar m i) :=
  measurable_vilenkinFiltration_iff.2 fun _ _ hy ↦ vilenkinChar_eq_of_mem_vilenkinInterval hi hy

end FiltrationAndCosets

/-! ### Conditional Expectation `vilenkinCondExp` -/

/-- The $n$-th Vilenkin conditional expectation $E_n f(x) = M_n \int_{I_n(x)} f(t)\,d\mu_m(t)$. -/
noncomputable def vilenkinCondExp (m : ℕ → ℕ) (n : ℕ) (f : VilenkinGroup m → ℂ)
    (x : VilenkinGroup m) : ℂ :=
  (vilenkinModulus m n : ℂ) * ∫ t in vilenkinInterval m n x, f t ∂vilenkinMeasure m
theorem vilenkinCondExp_def (m : ℕ → ℕ) (n : ℕ) (f : VilenkinGroup m → ℂ)
    (x : VilenkinGroup m) : vilenkinCondExp m n f x =
      (vilenkinModulus m n : ℂ) * ∫ t in vilenkinInterval m n x, f t ∂vilenkinMeasure m := by rfl

section CondExpAPI
variable {m : ℕ → ℕ}

/-- Normalized coset-average form $E_n f(x) = \mu_m(I_n(x))^{-1} \int_{I_n(x)} f\,d\mu_m$. -/
theorem vilenkinCondExp_eq_inv_measureReal_mul_setIntegral [IsVilenkinSeq m] (n : ℕ)
    (f : VilenkinGroup m → ℂ) (x : VilenkinGroup m) :
    vilenkinCondExp m n f x = (((vilenkinMeasure m).real (vilenkinInterval m n x))⁻¹ : ℂ) *
      ∫ t in vilenkinInterval m n x, f t ∂vilenkinMeasure m := by
  rw [vilenkinCondExp_def, measureReal_vilenkinInterval, Complex.ofReal_inv, inv_inv,
    Complex.ofReal_natCast]
/-- At level `0`, `vilenkinCondExp m 0 f x` equals the full Haar integral of `f`. -/
theorem vilenkinCondExp_zero_level (m : ℕ → ℕ) (f : VilenkinGroup m → ℂ) (x : VilenkinGroup m) :
    vilenkinCondExp m 0 f x = ∫ t, f t ∂vilenkinMeasure m := by simp [vilenkinCondExp_def]
/-- Exact identity $E_n f(x) = S_{M_n} f(x)$ for $f \in L^1(G_m, \mu_m)$. -/
theorem vilenkinCondExp_eq_vilenkinPartialSum_vilenkinModulus [IsVilenkinSeq m]
    {f : VilenkinGroup m → ℂ} (hf : Integrable f (vilenkinMeasure m)) (n : ℕ)
    (x : VilenkinGroup m) :
    vilenkinCondExp m n f x = vilenkinPartialSum m (vilenkinModulus m n) f x :=
  (vilenkinPartialSum_vilenkinModulus hf n x).symm

private lemma vilenkinCondExp_eq_of_mem_vilenkinInterval {n : ℕ} (f : VilenkinGroup m → ℂ)
    {x y : VilenkinGroup m} (hy : y ∈ vilenkinInterval m n x) :
    vilenkinCondExp m n f y = vilenkinCondExp m n f x := by
  rw [vilenkinCondExp_def, vilenkinCondExp_def, vilenkinInterval_eq_of_mem hy]
/-- For every function `f`, `vilenkinCondExp m n f` is $\mathcal{F}_n$-measurable. -/
theorem measurable_vilenkinCondExp_filtration [IsVilenkinSeq m] (n : ℕ)
    (f : VilenkinGroup m → ℂ) : Measurable[vilenkinFiltration m n] (vilenkinCondExp m n f) :=
  measurable_vilenkinFiltration_iff.2 fun _ _ hy ↦ vilenkinCondExp_eq_of_mem_vilenkinInterval f hy
/-- Every conditional expectation `vilenkinCondExp m n f` is continuous on `VilenkinGroup m`. -/
@[fun_prop] theorem continuous_vilenkinCondExp [IsVilenkinSeq m] (n : ℕ)
    (f : VilenkinGroup m → ℂ) : Continuous (vilenkinCondExp m n f) :=
  continuous_of_measurable_vilenkinFiltration (measurable_vilenkinCondExp_filtration n f)
/-- Every conditional expectation `vilenkinCondExp m n f` is Borel measurable. -/
@[fun_prop] theorem measurable_vilenkinCondExp [IsVilenkinSeq m] (n : ℕ)
    (f : VilenkinGroup m → ℂ) : Measurable (vilenkinCondExp m n f) :=
  measurable_of_measurable_vilenkinFiltration (measurable_vilenkinCondExp_filtration n f)
/-- Every `vilenkinCondExp m n f` belongs to $L^q(G_m, \mu_m)$ for all $q \in [0, \infty]$. -/
theorem memLp_vilenkinCondExp [IsVilenkinSeq m] (n : ℕ) (f : VilenkinGroup m → ℂ) (q : ℝ≥0∞) :
    MemLp (vilenkinCondExp m n f) q (vilenkinMeasure m) :=
  memLp_of_measurable_vilenkinFiltration (measurable_vilenkinCondExp_filtration n f) q
/-- Every `vilenkinCondExp m n f` is Haar integrable on `VilenkinGroup m`. -/
theorem integrable_vilenkinCondExp [IsVilenkinSeq m] (n : ℕ) (f : VilenkinGroup m → ℂ) :
    Integrable (vilenkinCondExp m n f) (vilenkinMeasure m) :=
  integrable_of_measurable_vilenkinFiltration (measurable_vilenkinCondExp_filtration n f)

@[simp] theorem vilenkinCondExp_zero (m : ℕ → ℕ) (n : ℕ) : vilenkinCondExp m n 0 = 0 := by
  ext x; simp [vilenkinCondExp_def]
@[simp] theorem vilenkinCondExp_const [IsVilenkinSeq m] (n : ℕ) (c : ℂ) :
    vilenkinCondExp m n (fun _ ↦ c) = fun _ ↦ c := by
  ext x; have hM : (vilenkinModulus m n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (vilenkinModulus_ne_zero n)
  rw [vilenkinCondExp_def, setIntegral_const, Complex.real_smul, measureReal_vilenkinInterval,
    Complex.ofReal_inv, Complex.ofReal_natCast, ← mul_assoc, mul_inv_cancel₀ hM, one_mul]
/-- Additivity of `vilenkinCondExp` on integrable functions. -/
theorem vilenkinCondExp_add {f g : VilenkinGroup m → ℂ}
    (hf : Integrable f (vilenkinMeasure m)) (hg : Integrable g (vilenkinMeasure m)) (n : ℕ) :
    vilenkinCondExp m n (f + g) = vilenkinCondExp m n f + vilenkinCondExp m n g := by
  ext x; simp only [vilenkinCondExp_def, Pi.add_apply, ← mul_add]
  rw [integral_add hf.integrableOn hg.integrableOn]
/-- Negation linearity of `vilenkinCondExp`. -/
theorem vilenkinCondExp_neg (m : ℕ → ℕ) (n : ℕ) (f : VilenkinGroup m → ℂ) :
    vilenkinCondExp m n (-f) = -vilenkinCondExp m n f := by
  ext x; simp [vilenkinCondExp_def, Pi.neg_apply, integral_neg]
/-- Subtraction linearity of `vilenkinCondExp` on integrable functions. -/
theorem vilenkinCondExp_sub {f g : VilenkinGroup m → ℂ}
    (hf : Integrable f (vilenkinMeasure m)) (hg : Integrable g (vilenkinMeasure m)) (n : ℕ) :
    vilenkinCondExp m n (f - g) = vilenkinCondExp m n f - vilenkinCondExp m n g := by
  ext x; simp only [vilenkinCondExp_def, Pi.sub_apply, ← mul_sub]
  rw [integral_sub hf.integrableOn hg.integrableOn]
/-- Complex scalar linearity of `vilenkinCondExp`. -/
theorem vilenkinCondExp_smul (m : ℕ → ℕ) (n : ℕ) (c : ℂ) (f : VilenkinGroup m → ℂ) :
    vilenkinCondExp m n (c • f) = c • vilenkinCondExp m n f := by
  ext x; simp only [vilenkinCondExp_def, Pi.smul_apply, smul_eq_mul, integral_const_mul]; ring
/-- Real scalar linearity of `vilenkinCondExp`. -/
theorem vilenkinCondExp_real_smul (m : ℕ → ℕ) (n : ℕ) (r : ℝ) (f : VilenkinGroup m → ℂ) :
    vilenkinCondExp m n (r • f) = r • vilenkinCondExp m n f := by
  simpa [Complex.real_smul] using vilenkinCondExp_smul m n (r : ℂ) f
/-- Finite-sum linearity of `vilenkinCondExp` on integrable families. -/
theorem vilenkinCondExp_finset_sum {ι : Type*} (s : Finset ι) {f : ι → VilenkinGroup m → ℂ}
    (hf : ∀ i ∈ s, Integrable (f i) (vilenkinMeasure m)) (n : ℕ) :
    vilenkinCondExp m n (fun x ↦ ∑ i ∈ s, f i x) =
      fun x ↦ ∑ i ∈ s, vilenkinCondExp m n (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => change vilenkinCondExp m n 0 = 0; exact vilenkinCondExp_zero m n
  | insert a s ha ih =>
    have hint_s : Integrable (fun x ↦ ∑ i ∈ s, f i x) (vilenkinMeasure m) :=
      integrable_finsetSum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [show (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x from
        funext fun x ↦ by simp [Finset.sum_insert ha],
      vilenkinCondExp_add (hf a (Finset.mem_insert_self a s)) hint_s,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]
    ext x; simp [Finset.sum_insert ha]

/-- Real-valued preservation: `(∀ x, (f x).im = 0)` implies `(vilenkinCondExp m n f x).im = 0`. -/
theorem im_vilenkinCondExp_eq_zero (m : ℕ → ℕ) (n : ℕ) {f : VilenkinGroup m → ℂ}
    (hf : ∀ x, (f x).im = 0) (x : VilenkinGroup m) : (vilenkinCondExp m n f x).im = 0 := by
  rw [vilenkinCondExp_def]
  by_cases hi : IntegrableOn f (vilenkinInterval m n x) (vilenkinMeasure m)
  · have him : (∫ t in vilenkinInterval m n x, f t ∂vilenkinMeasure m).im = 0 := by
      rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hi]; simp [hf]
    simp [him]
  · rw [integral_undef hi]; simp

private lemma setIntegral_vilenkinCondExp_vilenkinInterval [IsVilenkinSeq m] (n : ℕ)
    (f : VilenkinGroup m → ℂ) (z : VilenkinGroup m) :
    ∫ x in vilenkinInterval m n z, vilenkinCondExp m n f x ∂vilenkinMeasure m =
      ∫ x in vilenkinInterval m n z, f x ∂vilenkinMeasure m := by
  have hM : (vilenkinModulus m n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (vilenkinModulus_ne_zero n)
  rw [setIntegral_congr_fun (measurableSet_vilenkinInterval n z)
      (fun x hx ↦ vilenkinCondExp_eq_of_mem_vilenkinInterval f hx),
    setIntegral_const, Complex.real_smul, measureReal_vilenkinInterval, vilenkinCondExp_def,
    Complex.ofReal_inv, Complex.ofReal_natCast, ← mul_assoc, inv_mul_cancel₀ hM, one_mul]

/-- Set-integral identity $\int_A E_n f\,d\mu_m = \int_A f\,d\mu_m$ for $A \in \mathcal{F}_n$. -/
theorem setIntegral_vilenkinCondExp [IsVilenkinSeq m] {f : VilenkinGroup m → ℂ}
    (hf : Integrable f (vilenkinMeasure m)) {n : ℕ} {A : Set (VilenkinGroup m)}
    (hA : MeasurableSet[vilenkinFiltration m n] A) :
    ∫ x in A, vilenkinCondExp m n f x ∂vilenkinMeasure m = ∫ x in A, f x ∂vilenkinMeasure m := by
  obtain ⟨S, rfl⟩ := measurableSet_vilenkinFiltration_iff_exists_finset.1 hA
  have hdisj := (pairwiseDisjoint_vilenkinInterval_vilenkinCosetRep (m := m) n).set_pairwise (↑S)
  rw [integral_biUnion_finset S (fun _ _ ↦ measurableSet_vilenkinInterval n _) hdisj
      (fun _ _ ↦ (integrable_vilenkinCondExp n f).integrableOn),
    integral_biUnion_finset S (fun _ _ ↦ measurableSet_vilenkinInterval n _) hdisj
      (fun _ _ ↦ hf.integrableOn)]
  exact Finset.sum_congr rfl fun _ _ ↦ setIntegral_vilenkinCondExp_vilenkinInterval n f _
/-- Full-space expectation invariance $\int_{G_m} E_n f\,d\mu_m = \int_{G_m} f\,d\mu_m$. -/
theorem integral_vilenkinCondExp [IsVilenkinSeq m] {f : VilenkinGroup m → ℂ}
    (hf : Integrable f (vilenkinMeasure m)) (n : ℕ) :
    ∫ x, vilenkinCondExp m n f x ∂vilenkinMeasure m = ∫ x, f x ∂vilenkinMeasure m := by
  simpa using setIntegral_vilenkinCondExp hf (n := n) (A := Set.univ) MeasurableSet.univ
/-- Any $\mathcal{F}_n$-measurable function is fixed pointwise by `vilenkinCondExp m n`. -/
theorem vilenkinCondExp_eq_self_of_measurable [IsVilenkinSeq m] {n : ℕ}
    {g : VilenkinGroup m → ℂ} (hg : Measurable[vilenkinFiltration m n] g) :
    vilenkinCondExp m n g = g := by
  ext x; have hM : (vilenkinModulus m n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (vilenkinModulus_ne_zero n)
  rw [vilenkinCondExp_def, setIntegral_congr_fun (measurableSet_vilenkinInterval n x)
      (fun y hy ↦ measurable_vilenkinFiltration_iff.1 hg x y hy),
    setIntegral_const, Complex.real_smul, measureReal_vilenkinInterval, Complex.ofReal_inv,
    Complex.ofReal_natCast, ← mul_assoc, mul_inv_cancel₀ hM, one_mul]
/-- Tower property $E_n(E_k f) = E_n f$ for $n \le k$ and $f \in L^1(G_m, \mu_m)$. -/
theorem vilenkinCondExp_vilenkinCondExp [IsVilenkinSeq m] {f : VilenkinGroup m → ℂ}
    (hf : Integrable f (vilenkinMeasure m)) {n k : ℕ} (hnk : n ≤ k) :
    vilenkinCondExp m n (vilenkinCondExp m k f) = vilenkinCondExp m n f := by
  ext x; rw [vilenkinCondExp_def, vilenkinCondExp_def, setIntegral_vilenkinCondExp hf
    (vilenkinFiltration_mono hnk _ (measurableSet_vilenkinInterval_filtration n x))]
/-- Indicator factor-out: for $A \in \mathcal{F}_n$, $E_n(\mathbf{1}_A f) = \mathbf{1}_A E_n f$. -/
theorem vilenkinCondExp_indicator [IsVilenkinSeq m] {n : ℕ} {A : Set (VilenkinGroup m)}
    (hA : MeasurableSet[vilenkinFiltration m n] A) (f : VilenkinGroup m → ℂ) :
    vilenkinCondExp m n (A.indicator f) = A.indicator (vilenkinCondExp m n f) := by
  ext x; by_cases hx : x ∈ A
  · rw [Set.indicator_of_mem hx, vilenkinCondExp_def, vilenkinCondExp_def,
      setIntegral_congr_fun (measurableSet_vilenkinInterval n x)
        (fun y hy ↦ Set.indicator_of_mem (measurableSet_vilenkinFiltration_iff.1 hA x hx hy) _)]
  · have hdisj : ∀ y ∈ vilenkinInterval m n x, y ∉ A := fun y hy hyA ↦
      hx (measurableSet_vilenkinFiltration_iff.1 hA y hyA
        (by rw [vilenkinInterval_eq_of_mem hy]; exact self_mem_vilenkinInterval n x))
    rw [Set.indicator_of_notMem hx, vilenkinCondExp_def,
      setIntegral_congr_fun (measurableSet_vilenkinInterval n x)
        (g := 0) (fun y hy ↦ Set.indicator_of_notMem (hdisj y hy) _)]; simp
/-- Almost-everywhere congruence for `vilenkinCondExp`. -/
theorem vilenkinCondExp_congr_ae {f g : VilenkinGroup m → ℂ}
    (hfg : f =ᵐ[vilenkinMeasure m] g) (n : ℕ) :
    vilenkinCondExp m n f = vilenkinCondExp m n g := by
  ext x; rw [vilenkinCondExp_def, vilenkinCondExp_def, setIntegral_congr_ae
    (measurableSet_vilenkinInterval n x) (hfg.mono fun _ h _ ↦ h)]

private lemma norm_vilenkinCondExp_le_of_ae_bound [IsVilenkinSeq m] {f : VilenkinGroup m → ℂ}
    {C : ℝ} (hC : ∀ᵐ t ∂vilenkinMeasure m, ‖f t‖ ≤ C) (n : ℕ) (x : VilenkinGroup m) :
    ‖vilenkinCondExp m n f x‖ ≤ C := by
  have hM : (vilenkinModulus m n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (vilenkinModulus_ne_zero n)
  rw [vilenkinCondExp_def, norm_mul, Complex.norm_natCast]
  have hle := norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top _ _) (ae_restrict_of_ae hC)
    (s := vilenkinInterval m n x)
  rw [measureReal_vilenkinInterval] at hle
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq
    (by rw [mul_comm C, ← mul_assoc, mul_inv_cancel₀ hM, one_mul])
/-- Pointwise $L^\infty$ bound $\|E_n f(x)\| \le \|f\|_{L^\infty(G_m)}$ for $f \in L^\infty$. -/
theorem norm_vilenkinCondExp_le_eLpNorm_top [IsVilenkinSeq m] {f : VilenkinGroup m → ℂ}
    (hf : MemLp f ⊤ (vilenkinMeasure m)) (n : ℕ) (x : VilenkinGroup m) :
    ‖vilenkinCondExp m n f x‖ ≤ (eLpNorm f ⊤ (vilenkinMeasure m)).toReal := by
  refine norm_vilenkinCondExp_le_of_ae_bound ?_ n x
  filter_upwards [eNorm_ae_le_eLpNormEssSup f (vilenkinMeasure m)] with t ht
  rw [← eLpNorm_exponent_top hf.aestronglyMeasurable] at ht
  exact (ENNReal.ofReal_le_iff_le_toReal hf.eLpNorm_lt_top.ne).1 ((ofReal_norm (f t)).le.trans ht)
/-- $L^\infty$ contraction $\|E_n f\|_{L^\infty(G_m)} \le \|f\|_{L^\infty(G_m)}$. -/
theorem eLpNorm_vilenkinCondExp_top_le [IsVilenkinSeq m] (n : ℕ) (f : VilenkinGroup m → ℂ) :
    eLpNorm (vilenkinCondExp m n f) ⊤ (vilenkinMeasure m) ≤ eLpNorm f ⊤ (vilenkinMeasure m) := by
  rcases eq_top_or_lt_top (eLpNorm f ⊤ (vilenkinMeasure m)) with htop | hlt
  · rw [htop]; exact le_top
  · rw [eLpNorm_exponent_top (measurable_vilenkinCondExp n f).aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_eNorm_bound (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal
      (norm_vilenkinCondExp_le_eLpNorm_top
        ((memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero).2 hlt) n x)).trans
      ENNReal.ofReal_toReal_le
/-- $L^1$ contraction $\int_{G_m} \|E_n f\|\,d\mu_m \le \int_{G_m} \|f\|\,d\mu_m$. -/
theorem integral_norm_vilenkinCondExp_le [IsVilenkinSeq m] {f : VilenkinGroup m → ℂ}
    (hf : Integrable f (vilenkinMeasure m)) (n : ℕ) :
    ∫ x, ‖vilenkinCondExp m n f x‖ ∂vilenkinMeasure m ≤ ∫ x, ‖f x‖ ∂vilenkinMeasure m := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (∀ k : Fin n, ZMod (m k))) : Set _)
      (fun p ↦ vilenkinInterval m n (vilenkinCosetRep m p)) :=
    (pairwiseDisjoint_vilenkinInterval_vilenkinCosetRep (m := m) n).set_pairwise _
  have huniv : (⋃ p ∈ (Finset.univ : Finset (∀ k : Fin n, ZMod (m k))),
      vilenkinInterval m n (vilenkinCosetRep m p)) = Set.univ := by
    simpa using iUnion_vilenkinInterval_vilenkinCosetRep (m := m) n
  rw [← setIntegral_univ (f := fun x ↦ ‖vilenkinCondExp m n f x‖),
    ← setIntegral_univ (f := fun x ↦ ‖f x‖), ← huniv,
    integral_biUnion_finset Finset.univ (fun _ _ ↦ measurableSet_vilenkinInterval n _) hdisj
      (fun _ _ ↦ (integrable_vilenkinCondExp n f).norm.integrableOn),
    integral_biUnion_finset Finset.univ (fun _ _ ↦ measurableSet_vilenkinInterval n _) hdisj
      (fun _ _ ↦ hf.norm.integrableOn)]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  let z := vilenkinCosetRep m p
  have hM : (vilenkinModulus m n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (vilenkinModulus_ne_zero n)
  rw [setIntegral_congr_fun (measurableSet_vilenkinInterval n z)
      (fun x hx ↦ congrArg norm (vilenkinCondExp_eq_of_mem_vilenkinInterval f hx)),
    setIntegral_const, smul_eq_mul, measureReal_vilenkinInterval, vilenkinCondExp_def, norm_mul,
    Complex.norm_natCast, ← mul_assoc, inv_mul_cancel₀ hM, one_mul]
  exact norm_integral_le_integral_norm _

end CondExpAPI

/-! ### Vilenkin Martingales, Fourier Stabilization, and $L^2$/$L^\infty$ Representation -/

/-- A Vilenkin martingale $f = (f^{(n)})_{n \in \mathbb{N}}$ on `VilenkinGroup m`: an adapted
sequence of $\mathcal{F}_n$-measurable functions satisfying $E_n(f^{(k)}) = f^{(n)}$ ($n \le k$). -/
@[ext]
structure VilenkinMartingale (m : ℕ → ℕ) where
  /-- Underlying levelwise function sequence $n \mapsto f^{(n)}$. -/
  toFun : ℕ → VilenkinGroup m → ℂ
  /-- Each level $f^{(n)}$ is $\mathcal{F}_n$-measurable. -/
  measurable_level : ∀ n, Measurable[vilenkinFiltration m n] (toFun n)
  /-- Martingale conditional-expectation law $E_n(f^{(k)}) = f^{(n)}$ for $n \le k$. -/
  condExp_level : ∀ ⦃n k⦄, n ≤ k → vilenkinCondExp m n (toFun k) = toFun n

/-- Predicate characterizing Vilenkin martingale sequences $F : \mathbb{N} \to G_m \to \mathbb{C}$
with explicit levelwise integrability, $\mathcal{F}_n$-measurability, and $E_n(F_k) = F_n$. -/
def IsVilenkinMartingale (m : ℕ → ℕ) (F : ℕ → VilenkinGroup m → ℂ) : Prop :=
  (∀ n, Integrable (F n) (vilenkinMeasure m)) ∧ (∀ n, Measurable[vilenkinFiltration m n] (F n)) ∧
    ∀ ⦃n k⦄, n ≤ k → vilenkinCondExp m n (F k) = F n
theorem isVilenkinMartingale_def (m : ℕ → ℕ) (F : ℕ → VilenkinGroup m → ℂ) :
    IsVilenkinMartingale m F = ((∀ n, Integrable (F n) (vilenkinMeasure m)) ∧
      (∀ n, Measurable[vilenkinFiltration m n] (F n)) ∧
      ∀ ⦃n k⦄, n ≤ k → vilenkinCondExp m n (F k) = F n) := by rfl
@[grind =] theorem isVilenkinMartingale_iff {m : ℕ → ℕ} {F : ℕ → VilenkinGroup m → ℂ} :
    IsVilenkinMartingale m F ↔ (∀ n, Integrable (F n) (vilenkinMeasure m)) ∧
      (∀ n, Measurable[vilenkinFiltration m n] (F n)) ∧
      ∀ ⦃n k⦄, n ≤ k → vilenkinCondExp m n (F k) = F n := by rfl
/-- Under `[IsVilenkinSeq m]`, levelwise integrability in `IsVilenkinMartingale` is automatic. -/
theorem isVilenkinMartingale_iff_measurable_and_condExp {m : ℕ → ℕ} [IsVilenkinSeq m]
    {F : ℕ → VilenkinGroup m → ℂ} : IsVilenkinMartingale m F ↔
      (∀ n, Measurable[vilenkinFiltration m n] (F n)) ∧
      ∀ ⦃n k⦄, n ≤ k → vilenkinCondExp m n (F k) = F n :=
  ⟨fun h ↦ h.2, fun ⟨hm, hc⟩ ↦ ⟨fun n ↦ integrable_of_measurable_vilenkinFiltration (hm n), hm, hc⟩⟩

namespace VilenkinMartingale
variable {m : ℕ → ℕ}

/-- Function-coercion sending `f : VilenkinMartingale m` to `f.toFun`. -/
instance instCoeFun : CoeFun (VilenkinMartingale m) (fun _ ↦ ℕ → VilenkinGroup m → ℂ) := ⟨toFun⟩
@[simp] theorem mk_apply (F : ℕ → VilenkinGroup m → ℂ) (hm hc) (n : ℕ) (x : VilenkinGroup m) :
    (VilenkinMartingale.mk F hm hc : VilenkinMartingale m) n x = F n x := by rfl
/-- Pointwise extensionality for Vilenkin martingales. -/
theorem ext_apply {f g : VilenkinMartingale m} (h : ∀ n x, f n x = g n x) : f = g :=
  VilenkinMartingale.ext (funext fun n ↦ funext (h n))

/-- Every level `f n` is Borel measurable on `VilenkinGroup m`. -/
@[fun_prop] theorem measurable (f : VilenkinMartingale m) (n : ℕ) : Measurable (f n) :=
  measurable_of_measurable_vilenkinFiltration (f.measurable_level n)
/-- Every level `f n` is continuous on `VilenkinGroup m`. -/
@[fun_prop] theorem continuous [IsVilenkinSeq m] (f : VilenkinMartingale m) (n : ℕ) :
    Continuous (f n) := continuous_of_measurable_vilenkinFiltration (f.measurable_level n)
/-- Every level `f n` belongs to $L^q(G_m, \mu_m)$ for all $q \in [0, \infty]$. -/
theorem memLp [IsVilenkinSeq m] (f : VilenkinMartingale m) (n : ℕ) (q : ℝ≥0∞) :
    MemLp (f n) q (vilenkinMeasure m) :=
  memLp_of_measurable_vilenkinFiltration (f.measurable_level n) q
/-- Every level `f n` is Haar integrable on `VilenkinGroup m`. -/
theorem integrable [IsVilenkinSeq m] (f : VilenkinMartingale m) (n : ℕ) :
    Integrable (f n) (vilenkinMeasure m) :=
  integrable_of_measurable_vilenkinFiltration (f.measurable_level n)
/-- Conditional expectation law $E_n(f^{(k)}) = f^{(n)}$ for $n \le k$. -/
theorem condExp_eq (f : VilenkinMartingale m) {n k : ℕ} (h : n ≤ k) :
    vilenkinCondExp m n (f k) = f n := f.condExp_level h
/-- Every `VilenkinMartingale m` satisfies `IsVilenkinMartingale m`. -/
theorem isVilenkinMartingale [IsVilenkinSeq m] (f : VilenkinMartingale m) :
    IsVilenkinMartingale m f := ⟨f.integrable, f.measurable_level, f.condExp_level⟩

/-- Zero Vilenkin martingale. -/
instance instZero : Zero (VilenkinMartingale m) :=
  ⟨⟨0, fun _ ↦ measurable_const, fun _ _ _ ↦ vilenkinCondExp_zero m _⟩⟩
/-- Pointwise addition of Vilenkin martingales. -/
instance instAdd [IsVilenkinSeq m] : Add (VilenkinMartingale m) where
  add f g := ⟨f + g, fun n ↦ (f.measurable_level n).add (g.measurable_level n), fun n k h ↦ by
    change vilenkinCondExp m n (f k + g k) = f n + g n
    rw [vilenkinCondExp_add (f.integrable k) (g.integrable k), f.condExp_eq h, g.condExp_eq h]⟩
/-- Pointwise negation of Vilenkin martingales. -/
instance instNeg : Neg (VilenkinMartingale m) where
  neg f := ⟨-f, fun n ↦ (f.measurable_level n).neg, fun n k h ↦ by
    change vilenkinCondExp m n (-f k) = -f n; rw [vilenkinCondExp_neg, f.condExp_eq h]⟩
/-- Pointwise subtraction of Vilenkin martingales. -/
instance instSub [IsVilenkinSeq m] : Sub (VilenkinMartingale m) where
  sub f g := ⟨f - g, fun n ↦ (f.measurable_level n).sub (g.measurable_level n), fun n k h ↦ by
    change vilenkinCondExp m n (f k - g k) = f n - g n
    rw [vilenkinCondExp_sub (f.integrable k) (g.integrable k), f.condExp_eq h, g.condExp_eq h]⟩
/-- Complex scalar multiplication on Vilenkin martingales. -/
instance instSMulComplex : SMul ℂ (VilenkinMartingale m) where
  smul c f := ⟨c • ⇑f, fun n ↦ (f.measurable_level n).const_smul c, fun n k h ↦ by
    change vilenkinCondExp m n (c • f k) = c • f n; rw [vilenkinCondExp_smul, f.condExp_eq h]⟩
/-- Real scalar multiplication on Vilenkin martingales. -/
noncomputable instance instSMulReal : SMul ℝ (VilenkinMartingale m) where
  smul r f := ⟨r • ⇑f, fun n ↦ (f.measurable_level n).const_smul r, fun n k h ↦ by
    change vilenkinCondExp m n (r • f k) = r • f n; rw [vilenkinCondExp_real_smul, f.condExp_eq h]⟩
/-- Natural scalar multiplication on Vilenkin martingales. -/
instance instSMulNat : SMul ℕ (VilenkinMartingale m) where
  smul d f := ⟨d • ⇑f, fun n ↦ (f.measurable_level n).const_smul d, fun n k h ↦ by
    have hs : ∀ g : VilenkinGroup m → ℂ, d • g = (d : ℂ) • g := fun g ↦ funext fun _ ↦ by
      simp [nsmul_eq_mul]
    change vilenkinCondExp m n (d • f k) = d • f n
    rw [hs, hs, vilenkinCondExp_smul, f.condExp_eq h]⟩
/-- Integer scalar multiplication on Vilenkin martingales. -/
instance instSMulInt : SMul ℤ (VilenkinMartingale m) where
  smul z f := ⟨z • ⇑f, fun n ↦ (f.measurable_level n).const_smul z, fun n k h ↦ by
    have hs : ∀ g : VilenkinGroup m → ℂ, z • g = (z : ℂ) • g := fun g ↦ funext fun _ ↦ by
      simp [zsmul_eq_mul]
    change vilenkinCondExp m n (z • f k) = z • f n
    rw [hs, hs, vilenkinCondExp_smul, f.condExp_eq h]⟩

@[simp, grind =] theorem zero_apply (n : ℕ) (x : VilenkinGroup m) :
    (0 : VilenkinMartingale m) n x = 0 := by rfl
@[simp, grind =] theorem add_apply [IsVilenkinSeq m] (f g : VilenkinMartingale m) (n : ℕ)
    (x : VilenkinGroup m) : (f + g) n x = f n x + g n x := by rfl
@[simp, grind =] theorem neg_apply (f : VilenkinMartingale m) (n : ℕ)
    (x : VilenkinGroup m) : (-f) n x = -f n x := by rfl
@[simp, grind =] theorem sub_apply [IsVilenkinSeq m] (f g : VilenkinMartingale m) (n : ℕ)
    (x : VilenkinGroup m) : (f - g) n x = f n x - g n x := by rfl
@[simp, grind =] theorem smul_apply (c : ℂ) (f : VilenkinMartingale m) (n : ℕ)
    (x : VilenkinGroup m) : (c • f) n x = c * f n x := by rfl
@[simp, grind =] theorem real_smul_apply (r : ℝ) (f : VilenkinMartingale m)
    (n : ℕ) (x : VilenkinGroup m) : (r • f) n x = r • f n x := by rfl

/-- Additive commutative group structure on `VilenkinMartingale m`. -/
instance instAddCommGroup [IsVilenkinSeq m] : AddCommGroup (VilenkinMartingale m) :=
  Function.Injective.addCommGroup toFun (fun _ _ ↦ VilenkinMartingale.ext) rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- Complex vector space structure on `VilenkinMartingale m`. -/
instance instModuleComplex [IsVilenkinSeq m] : Module ℂ (VilenkinMartingale m) :=
  Function.Injective.module ℂ ⟨⟨toFun, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ VilenkinMartingale.ext)
    (fun _ _ ↦ rfl)
/-- Real vector space structure on `VilenkinMartingale m`. -/
noncomputable instance instModuleReal [IsVilenkinSeq m] : Module ℝ (VilenkinMartingale m) :=
  Function.Injective.module ℝ ⟨⟨toFun, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ VilenkinMartingale.ext)
    (fun _ _ ↦ rfl)

@[simp, grind =] theorem finset_sum_apply [IsVilenkinSeq m] {ι : Type*} (s : Finset ι)
    (f : ι → VilenkinMartingale m) (n : ℕ) (x : VilenkinGroup m) :
    (∑ i ∈ s, f i) n x = ∑ i ∈ s, f i n x := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Constant Vilenkin martingale $(c)_{n \in \mathbb{N}}$. -/
def const (m : ℕ → ℕ) [IsVilenkinSeq m] (c : ℂ) : VilenkinMartingale m :=
  ⟨fun _ _ ↦ c, fun _ ↦ measurable_const, fun _ _ _ ↦ vilenkinCondExp_const _ c⟩
@[simp, grind =] theorem const_apply [IsVilenkinSeq m] (c : ℂ) (n : ℕ) (x : VilenkinGroup m) :
    const m c n x = c := by rfl

/-- Regular martingale $(E_n g)_{n \in \mathbb{N}}$ generated by $g \in L^1(G_m, \mu_m)$. -/
noncomputable def ofIntegrable (m : ℕ → ℕ) [IsVilenkinSeq m] (g : VilenkinGroup m → ℂ)
    (hg : Integrable g (vilenkinMeasure m)) : VilenkinMartingale m :=
  ⟨fun n ↦ vilenkinCondExp m n g, fun n ↦ measurable_vilenkinCondExp_filtration n g,
    fun _ _ hnk ↦ vilenkinCondExp_vilenkinCondExp hg hnk⟩
@[simp, grind =] theorem ofIntegrable_apply [IsVilenkinSeq m] (g : VilenkinGroup m → ℂ)
    (hg : Integrable g (vilenkinMeasure m)) (n : ℕ) (x : VilenkinGroup m) :
    ofIntegrable m g hg n x = vilenkinCondExp m n g x := by rfl
/-- Level evaluation of `ofIntegrable m g hg` as the $M_n$-th Vilenkin partial sum $S_{M_n} g$. -/
theorem ofIntegrable_eq_vilenkinPartialSum [IsVilenkinSeq m] (g : VilenkinGroup m → ℂ)
    (hg : Integrable g (vilenkinMeasure m)) (n : ℕ) (x : VilenkinGroup m) :
    ofIntegrable m g hg n x = vilenkinPartialSum m (vilenkinModulus m n) g x :=
  vilenkinCondExp_eq_vilenkinPartialSum_vilenkinModulus hg n x

/-- A Vilenkin martingale is real-valued if $(f^{(n)}(x)).\mathrm{im} = 0$ for all $n$ and $x$. -/
def IsRealValued (f : VilenkinMartingale m) : Prop := ∀ n x, (f n x).im = 0
theorem isRealValued_def (f : VilenkinMartingale m) : f.IsRealValued = ∀ n x, (f n x).im = 0 := by
  rfl
@[grind =] theorem isRealValued_iff {f : VilenkinMartingale m} :
    f.IsRealValued ↔ ∀ n x, (f n x).im = 0 := by rfl
/-- A Vilenkin martingale is zero-mean if $f^{(0)} \equiv 0$. -/
def IsZeroMean (f : VilenkinMartingale m) : Prop := ∀ x, f 0 x = 0
theorem isZeroMean_def (f : VilenkinMartingale m) : f.IsZeroMean = ∀ x, f 0 x = 0 := by rfl
@[grind =] theorem isZeroMean_iff {f : VilenkinMartingale m} :
    f.IsZeroMean ↔ ∀ x, f 0 x = 0 := by rfl
/-- Level `0` of any Vilenkin martingale equals the Haar integral of every level $f^{(n)}$. -/
theorem apply_zero_eq_integral (f : VilenkinMartingale m) (n : ℕ) (x : VilenkinGroup m) :
    f 0 x = ∫ t, f n t ∂vilenkinMeasure m := by
  rw [← f.condExp_eq (Nat.zero_le n), vilenkinCondExp_zero_level]

end VilenkinMartingale

/-- The $i$-th Fourier coefficient $\widehat{f}(i) = \lim_{k \to \infty} \widehat{f^{(k)}}(i)$. -/
noncomputable def vilenkinMartingaleFourierCoeff (m : ℕ → ℕ) (f : VilenkinMartingale m)
    (i : ℕ) : ℂ := Filter.limUnder Filter.atTop (fun k ↦ vilenkinFourierCoeff m (f k) i)
theorem vilenkinMartingaleFourierCoeff_def (m : ℕ → ℕ) (f : VilenkinMartingale m) (i : ℕ) :
    vilenkinMartingaleFourierCoeff m f i =
      Filter.limUnder Filter.atTop (fun k ↦ vilenkinFourierCoeff m (f k) i) := by rfl

/-- The $n$-th Fourier partial sum $S_n f(x) = \sum_{i=0}^{n-1} \widehat{f}(i)\psi_i(x)$. -/
noncomputable def vilenkinMartingalePartialSum (m : ℕ → ℕ) (n : ℕ) (f : VilenkinMartingale m)
    (x : VilenkinGroup m) : ℂ :=
  ∑ i ∈ Finset.range n, vilenkinMartingaleFourierCoeff m f i * vilenkinChar m i x
theorem vilenkinMartingalePartialSum_def (m : ℕ → ℕ) (n : ℕ) (f : VilenkinMartingale m)
    (x : VilenkinGroup m) : vilenkinMartingalePartialSum m n f x =
      ∑ i ∈ Finset.range n, vilenkinMartingaleFourierCoeff m f i * vilenkinChar m i x := by rfl

section MartingaleFourierAndRepr
variable {m : ℕ → ℕ}

/-- Fourier coefficients of a Vilenkin partial sum truncate cleanly at index $M$. -/
theorem vilenkinFourierCoeff_vilenkinPartialSum [IsVilenkinSeq m] (M : ℕ)
    (g : VilenkinGroup m → ℂ) (i : ℕ) :
    vilenkinFourierCoeff m (vilenkinPartialSum m M g) i =
      if i < M then vilenkinFourierCoeff m g i else 0 := by
  induction M with
  | zero =>
    have h0 : vilenkinPartialSum m 0 g = 0 := funext (vilenkinPartialSum_zero m g)
    simp [h0]
  | succ M ih =>
    have hsucc : vilenkinPartialSum m (M + 1) g =
        vilenkinPartialSum m M g + vilenkinFourierCoeff m g M • vilenkinChar m M :=
      funext (vilenkinPartialSum_succ m M g)
    rw [hsucc, vilenkinFourierCoeff_add (integrable_vilenkinPartialSum M g)
        ((integrable_vilenkinChar M).smul _),
      ih, vilenkinFourierCoeff_smul, vilenkinFourierCoeff_vilenkinChar]
    rcases lt_trichotomy i M with hlt | rfl | hgt
    · simp [hlt, Nat.lt_succ_of_lt hlt, hlt.ne']
    · simp
    · simp [Nat.not_lt.2 hgt.le, Nat.not_lt.2 (Nat.succ_le_of_lt hgt), hgt.ne]

/-- Martingale Fourier stabilization: $\widehat{f^{(k)}}(i) = \widehat{f^{(n)}}(i)$ for $i < M_n \le
M_k$. -/
theorem vilenkinFourierCoeff_martingale_eq_of_le [IsVilenkinSeq m] (f : VilenkinMartingale m)
    {i n k : ℕ} (hi : i < vilenkinModulus m n) (hnk : n ≤ k) :
    vilenkinFourierCoeff m (f k) i = vilenkinFourierCoeff m (f n) i := by
  rw [← f.condExp_eq hnk,
    funext (vilenkinCondExp_eq_vilenkinPartialSum_vilenkinModulus (f.integrable k) n),
    vilenkinFourierCoeff_vilenkinPartialSum]; simp [hi]

private lemma tendsto_vilenkinFourierCoeff_martingale_of_lt [IsVilenkinSeq m]
    (f : VilenkinMartingale m) {i n : ℕ} (hi : i < vilenkinModulus m n) :
    Filter.Tendsto (fun k ↦ vilenkinFourierCoeff m (f k) i) Filter.atTop
      (𝓝 (vilenkinFourierCoeff m (f n) i)) :=
  tendsto_const_nhds.congr' (Filter.eventually_atTop.2 ⟨n, fun _ hnk ↦
    (vilenkinFourierCoeff_martingale_eq_of_le f hi hnk).symm⟩)
/-- Whenever $i < M_n$, $\widehat{f}(i) = \widehat{f^{(n)}}(i)$. -/
theorem vilenkinMartingaleFourierCoeff_eq_of_lt [IsVilenkinSeq m] (f : VilenkinMartingale m)
    {i n : ℕ} (hi : i < vilenkinModulus m n) :
    vilenkinMartingaleFourierCoeff m f i = vilenkinFourierCoeff m (f n) i :=
  (tendsto_vilenkinFourierCoeff_martingale_of_lt f hi).limUnder_eq
/-- Convergence $\lim_{k \to \infty} \int_{G_m} f^{(k)} \overline{\psi_i}\,d\mu_m = \widehat{f}(i)$.
-/
theorem tendsto_vilenkinFourierCoeff_martingale [IsVilenkinSeq m] (f : VilenkinMartingale m)
    (i : ℕ) : Filter.Tendsto
      (fun k ↦ ∫ x, f k x * star (vilenkinChar m i x) ∂vilenkinMeasure m)
      Filter.atTop (𝓝 (vilenkinMartingaleFourierCoeff m f i)) := by
  simp_rw [← vilenkinFourierCoeff_def,
    vilenkinMartingaleFourierCoeff_eq_of_lt f (lt_vilenkinModulus_self i)]
  exact tendsto_vilenkinFourierCoeff_martingale_of_lt f (lt_vilenkinModulus_self i)

@[simp] theorem vilenkinMartingaleFourierCoeff_zero [IsVilenkinSeq m] (i : ℕ) :
    vilenkinMartingaleFourierCoeff m 0 i = 0 := by
  rw [vilenkinMartingaleFourierCoeff_eq_of_lt 0 (lt_vilenkinModulus_self i)]
  exact vilenkinFourierCoeff_zero m i
/-- Additivity of `vilenkinMartingaleFourierCoeff`. -/
theorem vilenkinMartingaleFourierCoeff_add [IsVilenkinSeq m] (f g : VilenkinMartingale m)
    (i : ℕ) : vilenkinMartingaleFourierCoeff m (f + g) i =
      vilenkinMartingaleFourierCoeff m f i + vilenkinMartingaleFourierCoeff m g i := by
  have hi := lt_vilenkinModulus_self (m := m) i
  rw [vilenkinMartingaleFourierCoeff_eq_of_lt (f + g) hi,
    vilenkinMartingaleFourierCoeff_eq_of_lt f hi, vilenkinMartingaleFourierCoeff_eq_of_lt g hi]
  exact vilenkinFourierCoeff_add (f.integrable i) (g.integrable i) i
/-- Negation linearity of `vilenkinMartingaleFourierCoeff`. -/
theorem vilenkinMartingaleFourierCoeff_neg [IsVilenkinSeq m] (f : VilenkinMartingale m) (i : ℕ) :
    vilenkinMartingaleFourierCoeff m (-f) i = -vilenkinMartingaleFourierCoeff m f i := by
  have hi := lt_vilenkinModulus_self (m := m) i
  rw [vilenkinMartingaleFourierCoeff_eq_of_lt (-f) hi, vilenkinMartingaleFourierCoeff_eq_of_lt f hi]
  exact vilenkinFourierCoeff_neg m (f i) i
/-- Subtraction linearity of `vilenkinMartingaleFourierCoeff`. -/
theorem vilenkinMartingaleFourierCoeff_sub [IsVilenkinSeq m] (f g : VilenkinMartingale m)
    (i : ℕ) : vilenkinMartingaleFourierCoeff m (f - g) i =
      vilenkinMartingaleFourierCoeff m f i - vilenkinMartingaleFourierCoeff m g i := by
  have hi := lt_vilenkinModulus_self (m := m) i
  rw [vilenkinMartingaleFourierCoeff_eq_of_lt (f - g) hi,
    vilenkinMartingaleFourierCoeff_eq_of_lt f hi, vilenkinMartingaleFourierCoeff_eq_of_lt g hi]
  exact vilenkinFourierCoeff_sub (f.integrable i) (g.integrable i) i
/-- Complex scalar linearity of `vilenkinMartingaleFourierCoeff`. -/
theorem vilenkinMartingaleFourierCoeff_smul [IsVilenkinSeq m] (c : ℂ) (f : VilenkinMartingale m)
    (i : ℕ) : vilenkinMartingaleFourierCoeff m (c • f) i =
      c * vilenkinMartingaleFourierCoeff m f i := by
  have hi := lt_vilenkinModulus_self (m := m) i
  rw [vilenkinMartingaleFourierCoeff_eq_of_lt (c • f) hi,
    vilenkinMartingaleFourierCoeff_eq_of_lt f hi]
  exact vilenkinFourierCoeff_smul m c (f i) i
/-- Real scalar linearity of `vilenkinMartingaleFourierCoeff`. -/
theorem vilenkinMartingaleFourierCoeff_real_smul [IsVilenkinSeq m] (r : ℝ)
    (f : VilenkinMartingale m) (i : ℕ) :
    vilenkinMartingaleFourierCoeff m (r • f) i = r • vilenkinMartingaleFourierCoeff m f i := by
  simpa [Complex.real_smul] using vilenkinMartingaleFourierCoeff_smul (r : ℂ) f i

@[simp] theorem vilenkinMartingalePartialSum_zero_index (m : ℕ → ℕ) (f : VilenkinMartingale m)
    (x : VilenkinGroup m) : vilenkinMartingalePartialSum m 0 f x = 0 := by
  simp [vilenkinMartingalePartialSum_def]
@[simp] theorem vilenkinMartingalePartialSum_zero [IsVilenkinSeq m] (n : ℕ)
    (x : VilenkinGroup m) : vilenkinMartingalePartialSum m n 0 x = 0 := by
  simp [vilenkinMartingalePartialSum_def]
/-- Whenever $n \le M_N$, `vilenkinMartingalePartialSum m n f` agrees with `vilenkinPartialSum` of
`f N`. -/
theorem vilenkinMartingalePartialSum_eq_of_le [IsVilenkinSeq m] (f : VilenkinMartingale m)
    {n N : ℕ} (hn : n ≤ vilenkinModulus m N) :
    vilenkinMartingalePartialSum m n f = vilenkinPartialSum m n (f N) := by
  ext x; rw [vilenkinMartingalePartialSum_def, vilenkinPartialSum_def]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [vilenkinMartingaleFourierCoeff_eq_of_lt f ((Finset.mem_range.1 hi).trans_le hn)]
/-- Exact recovery $S_{M_n} f = f^{(n)}$ of every martingale level from its Fourier series. -/
@[simp] theorem vilenkinMartingalePartialSum_vilenkinModulus [IsVilenkinSeq m]
    (f : VilenkinMartingale m) (n : ℕ) :
    vilenkinMartingalePartialSum m (vilenkinModulus m n) f = f n := by
  rw [vilenkinMartingalePartialSum_eq_of_le f le_rfl]
  ext x; rw [← vilenkinCondExp_eq_vilenkinPartialSum_vilenkinModulus (f.integrable n) n x,
    vilenkinCondExp_eq_self_of_measurable (f.measurable_level n)]
/-- Additivity of `vilenkinMartingalePartialSum`. -/
theorem vilenkinMartingalePartialSum_add [IsVilenkinSeq m] (n : ℕ) (f g : VilenkinMartingale m)
    (x : VilenkinGroup m) : vilenkinMartingalePartialSum m n (f + g) x =
      vilenkinMartingalePartialSum m n f x + vilenkinMartingalePartialSum m n g x := by
  simp [vilenkinMartingalePartialSum_def, vilenkinMartingaleFourierCoeff_add, add_mul,
    Finset.sum_add_distrib]
/-- Negation linearity of `vilenkinMartingalePartialSum`. -/
theorem vilenkinMartingalePartialSum_neg [IsVilenkinSeq m] (n : ℕ) (f : VilenkinMartingale m)
    (x : VilenkinGroup m) :
    vilenkinMartingalePartialSum m n (-f) x = -vilenkinMartingalePartialSum m n f x := by
  simp [vilenkinMartingalePartialSum_def, vilenkinMartingaleFourierCoeff_neg]
/-- Subtraction linearity of `vilenkinMartingalePartialSum`. -/
theorem vilenkinMartingalePartialSum_sub [IsVilenkinSeq m] (n : ℕ) (f g : VilenkinMartingale m)
    (x : VilenkinGroup m) : vilenkinMartingalePartialSum m n (f - g) x =
      vilenkinMartingalePartialSum m n f x - vilenkinMartingalePartialSum m n g x := by
  simp [vilenkinMartingalePartialSum_def, vilenkinMartingaleFourierCoeff_sub, sub_mul,
    Finset.sum_sub_distrib]
/-- Complex scalar linearity of `vilenkinMartingalePartialSum`. -/
theorem vilenkinMartingalePartialSum_smul [IsVilenkinSeq m] (c : ℂ) (n : ℕ)
    (f : VilenkinMartingale m) (x : VilenkinGroup m) :
    vilenkinMartingalePartialSum m n (c • f) x = c * vilenkinMartingalePartialSum m n f x := by
  simp only [vilenkinMartingalePartialSum_def, vilenkinMartingaleFourierCoeff_smul, mul_assoc,
    ← Finset.mul_sum]
/-- Real scalar linearity of `vilenkinMartingalePartialSum`. -/
theorem vilenkinMartingalePartialSum_real_smul [IsVilenkinSeq m] (r : ℝ) (n : ℕ)
    (f : VilenkinMartingale m) (x : VilenkinGroup m) :
    vilenkinMartingalePartialSum m n (r • f) x = r • vilenkinMartingalePartialSum m n f x := by
  simpa [Complex.real_smul] using vilenkinMartingalePartialSum_smul (r : ℂ) n f x
/-- Consistency of Fourier coefficients for regular martingales: $\widehat{(E_n g)}(i) =
\widehat{g}(i)$. -/
@[simp] theorem vilenkinMartingaleFourierCoeff_ofIntegrable [IsVilenkinSeq m]
    {g : VilenkinGroup m → ℂ} (hg : Integrable g (vilenkinMeasure m)) (i : ℕ) :
    vilenkinMartingaleFourierCoeff m (VilenkinMartingale.ofIntegrable m g hg) i =
      vilenkinFourierCoeff m g i := by
  have hi := lt_vilenkinModulus_self (m := m) i
  rw [vilenkinMartingaleFourierCoeff_eq_of_lt _ hi]
  change vilenkinFourierCoeff m (vilenkinCondExp m i g) i = vilenkinFourierCoeff m g i
  rw [funext (vilenkinCondExp_eq_vilenkinPartialSum_vilenkinModulus hg i),
    vilenkinFourierCoeff_vilenkinPartialSum]; simp [hi]
/-- Consistency of partial sums for regular martingales: $S_n(E_\bullet g) = S_n g$. -/
@[simp] theorem vilenkinMartingalePartialSum_ofIntegrable [IsVilenkinSeq m]
    {g : VilenkinGroup m → ℂ} (hg : Integrable g (vilenkinMeasure m)) (n : ℕ) :
    vilenkinMartingalePartialSum m n (VilenkinMartingale.ofIntegrable m g hg) =
      vilenkinPartialSum m n g := by
  ext x; simp [vilenkinMartingalePartialSum_def, vilenkinPartialSum_def]

private lemma integral_norm_sq_eq_toReal_eLpNorm_two_sq
    {h : VilenkinGroup m → ℂ} (hh : MemLp h 2 (vilenkinMeasure m)) :
    ∫ x, ‖h x‖ ^ 2 ∂vilenkinMeasure m = (eLpNorm h 2 (vilenkinMeasure m)).toReal ^ 2 := by
  have hinner : Complex.reCLM ⟪hh.toLp h, hh.toLp h⟫_ℂ = ∫ x, ‖h x‖ ^ 2 ∂vilenkinMeasure m := by
    rw [L2.inner_def, ← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
    refine integral_congr_ae (hh.coeFn_toLp.mono fun x hx ↦ ?_)
    change Complex.reCLM ⟪(hh.toLp h) x, (hh.toLp h) x⟫_ℂ = ‖h x‖ ^ 2
    rw [hx, RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.reCLM_apply, Complex.ofReal_re]
  have hsq : RCLike.re ⟪hh.toLp h, hh.toLp h⟫_ℂ = ‖hh.toLp h‖ ^ 2 := inner_self_eq_norm_sq _
  rw [← hinner, Complex.reCLM_apply, ← RCLike.re_to_complex, hsq, Lp.norm_toLp]

/-- $L^2$-bounded martingale representation: if $\sup_n \|f^{(n)}\|_{L^2(G_m)} < \infty$, there
exists a Borel $g \in L^2(G_m, \mu_m)$, unique up to $\mu_m$-null sets, with $E_n g = f^{(n)}$,
$\|f^{(n)} - g\|_{L^2(G_m)} \to 0$, and $\|g\|_{L^2(G_m)} = \sup_n \|f^{(n)}\|_{L^2(G_m)}$. -/
theorem exists_representing_fun_of_eLpNorm_two_bdd [IsVilenkinSeq m] (f : VilenkinMartingale m)
    (hbdd : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ n, eLpNorm (f n) 2 (vilenkinMeasure m) ≤ C) :
    ∃ g : VilenkinGroup m → ℂ, Measurable g ∧ MemLp g 2 (vilenkinMeasure m) ∧
      (∀ n, vilenkinCondExp m n g = f n) ∧
      Filter.Tendsto (fun n ↦ eLpNorm (f n - g) 2 (vilenkinMeasure m)) Filter.atTop (𝓝 0) ∧
      eLpNorm g 2 (vilenkinMeasure m) = (⨆ n, eLpNorm (f n) 2 (vilenkinMeasure m)) ∧
      ∀ g' : VilenkinGroup m → ℂ, MemLp g' 2 (vilenkinMeasure m) →
        (∀ n, vilenkinCondExp m n g' = f n) → g' =ᵐ[vilenkinMeasure m] g := by
  obtain ⟨C, hC_lt, hC⟩ := hbdd
  have hc : Memℓp (vilenkinMartingaleFourierCoeff m f) 2 := by
    refine memℓp_gen' (C := C.toReal ^ 2) fun s ↦ ?_
    let N := s.sup Nat.succ
    have hs_sub : s ⊆ Finset.range (vilenkinModulus m N) := fun i hi ↦ Finset.mem_range.2
      (((Nat.lt_succ_self i).trans_le (Finset.le_sup (f := Nat.succ) hi)).trans
        (lt_vilenkinModulus_self N))
    rw [Finset.sum_congr rfl (g := fun i ↦ ‖vilenkinFourierCoeff m (f N) i‖ ^ 2) fun i hi ↦ by
      rw [ENNReal.toReal_ofNat, Real.rpow_two,
        vilenkinMartingaleFourierCoeff_eq_of_lt f (Finset.mem_range.1 (hs_sub hi))]]
    refine ((hasSum_norm_vilenkinFourierCoeff_sq (f.memLp N 2)).summable.sum_le_tsum s
      (fun _ _ ↦ sq_nonneg _)).trans ?_
    rw [tsum_norm_vilenkinFourierCoeff_sq_eq (f.memLp N 2),
      integral_norm_sq_eq_toReal_eLpNorm_two_sq (f.memLp N 2)]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_mono hC_lt.ne (hC N)) 2
  let G : Lp ℂ 2 (vilenkinMeasure m) :=
    (vilenkinHilbertBasis m).repr.symm ⟨vilenkinMartingaleFourierCoeff m f, hc⟩
  let g : VilenkinGroup m → ℂ := (Lp.aestronglyMeasurable G).mk G
  have hg_meas : Measurable g := (Lp.aestronglyMeasurable G).stronglyMeasurable_mk.measurable
  have hg_ae : g =ᵐ[vilenkinMeasure m] G := (Lp.aestronglyMeasurable G).ae_eq_mk.symm
  have hg_mem2 : MemLp g 2 (vilenkinMeasure m) := (Lp.memLp G).ae_eq hg_ae.symm
  have hg_toLp : hg_mem2.toLp g = G := Lp.ext (hg_mem2.coeFn_toLp.trans hg_ae)
  have hg_int : Integrable g (vilenkinMeasure m) :=
    memLp_one_iff_integrable.1 (hg_mem2.mono_exponent one_le_two)
  have hg_coeff : ∀ i, vilenkinFourierCoeff m g i = vilenkinMartingaleFourierCoeff m f i :=
    fun i ↦ by rw [← vilenkinHilbertBasis_repr_apply hg_mem2 i, hg_toLp,
      LinearIsometryEquiv.apply_symm_apply, lp.coe_mk]
  have hg_cond : ∀ n, vilenkinCondExp m n g = f n := fun n ↦ by
    rw [funext (vilenkinCondExp_eq_vilenkinPartialSum_vilenkinModulus hg_int n),
      ← vilenkinMartingalePartialSum_vilenkinModulus f n]
    ext x; simp [vilenkinPartialSum_def, vilenkinMartingalePartialSum_def, hg_coeff]
  have htend_Lp : Filter.Tendsto
      (fun n ↦ (f.memLp n 2).toLp (f n)) Filter.atTop (𝓝 (hg_mem2.toLp g)) := by
    refine ((tendsto_vilenkinPartialSum_Lp_two hg_mem2).comp
      (strictMono_vilenkinModulus (m := m)).tendsto_atTop).congr fun n ↦ MemLp.toLp_congr
      (memLp_vilenkinPartialSum (vilenkinModulus m n) g 2) (f.memLp n 2)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [← vilenkinCondExp_eq_vilenkinPartialSum_vilenkinModulus hg_int n x, hg_cond n]
  have htend_eLp : Filter.Tendsto
      (fun n ↦ eLpNorm (f n - g) 2 (vilenkinMeasure m)) Filter.atTop (𝓝 0) := by
    have hofReal := (ENNReal.continuous_ofReal.tendsto 0).comp
      (by simpa using tendsto_iff_norm_sub_tendsto_zero.1 htend_Lp)
    rw [Function.comp_def, ENNReal.ofReal_zero] at hofReal
    exact hofReal.congr fun n ↦ by
      rw [← MemLp.toLp_sub (f.memLp n 2) hg_mem2, Lp.norm_toLp,
        ENNReal.ofReal_toReal ((f.memLp n 2).sub hg_mem2).eLpNorm_lt_top.ne]
  have hnorm_eq : eLpNorm g 2 (vilenkinMeasure m) = ⨆ n, eLpNorm (f n) 2 (vilenkinMeasure m) := by
    refine le_antisymm ?_ (iSup_le fun n ↦ ?_)
    · have hlim :=
        (tendsto_const_nhds (x := ⨆ k, eLpNorm (f k) 2 (vilenkinMeasure m))).add htend_eLp
      rw [add_zero] at hlim
      refine ge_of_tendsto' hlim fun n ↦ ?_
      calc eLpNorm g 2 (vilenkinMeasure m)
          = eLpNorm (f n + (g - f n)) 2 (vilenkinMeasure m) := by simp [add_sub_cancel]
        _ ≤ eLpNorm (f n) 2 (vilenkinMeasure m) + eLpNorm (g - f n) 2 (vilenkinMeasure m) :=
            eLpNorm_add_le one_le_two
        _ ≤ (⨆ k, eLpNorm (f k) 2 (vilenkinMeasure m)) +
              eLpNorm (f n - g) 2 (vilenkinMeasure m) := by
            rw [eLpNorm_sub_comm]
            exact add_le_add_left (le_iSup (fun k ↦ eLpNorm (f k) 2 (vilenkinMeasure m)) n) _
    · have hle_sq : (eLpNorm (f n) 2 (vilenkinMeasure m)).toReal ^ 2 ≤
          (eLpNorm g 2 (vilenkinMeasure m)).toReal ^ 2 := by
        rw [← integral_norm_sq_eq_toReal_eLpNorm_two_sq (f.memLp n 2),
          ← integral_norm_sq_eq_toReal_eLpNorm_two_sq hg_mem2,
          ← tsum_norm_vilenkinFourierCoeff_sq_eq (f.memLp n 2),
          ← tsum_norm_vilenkinFourierCoeff_sq_eq hg_mem2,
          tsum_eq_sum (s := Finset.range (vilenkinModulus m n)) fun i hi ↦ by
            rw [← hg_cond n,
              funext (vilenkinCondExp_eq_vilenkinPartialSum_vilenkinModulus hg_int n),
              vilenkinFourierCoeff_vilenkinPartialSum]
            simp [Finset.mem_range.not.1 hi],
          Finset.sum_congr rfl (g := fun i ↦ ‖vilenkinFourierCoeff m g i‖ ^ 2) fun i hi ↦ by
            rw [hg_coeff i, vilenkinMartingaleFourierCoeff_eq_of_lt f (Finset.mem_range.1 hi)]]
        exact (hasSum_norm_vilenkinFourierCoeff_sq hg_mem2).summable.sum_le_tsum _
          fun _ _ ↦ sq_nonneg _
      exact (ENNReal.toReal_le_toReal (f.memLp n 2).eLpNorm_lt_top.ne
        hg_mem2.eLpNorm_lt_top.ne).1 (by
          nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (f n) 2 (vilenkinMeasure m)),
            ENNReal.toReal_nonneg (a := eLpNorm g 2 (vilenkinMeasure m))])
  refine ⟨g, hg_meas, hg_mem2, hg_cond, htend_eLp, hnorm_eq, fun g' hg' hg'_cond ↦ ?_⟩
  have hg'_int : Integrable g' (vilenkinMeasure m) :=
    memLp_one_iff_integrable.1 (hg'.mono_exponent one_le_two)
  have hLp_eq : hg'.toLp g' = hg_mem2.toLp g := (vilenkinHilbertBasis m).repr.injective <| by
    ext i; have hi := lt_vilenkinModulus_self (m := m) i
    rw [vilenkinHilbertBasis_repr_apply hg' i, vilenkinHilbertBasis_repr_apply hg_mem2 i,
      hg_coeff i, vilenkinMartingaleFourierCoeff_eq_of_lt f hi, ← hg'_cond i,
      funext (vilenkinCondExp_eq_vilenkinPartialSum_vilenkinModulus hg'_int i),
      vilenkinFourierCoeff_vilenkinPartialSum]; simp [hi]
  exact hg'.coeFn_toLp.symm.trans (hLp_eq ▸ hg_mem2.coeFn_toLp)

/-- Uniform-bound martingale representation: if $\|f^{(n)}(x)\| \le K$ everywhere ($K \ge 0$),
there exists a Borel $g : G_m \to \mathbb{C}$ (real-valued whenever $f$ is real-valued) satisfying
$\|g(x)\| \le K$ everywhere, $E_n g = f^{(n)}$ for all $n$, and $\|f^{(n)} - g\|_{L^2(G_m)} \to 0$.
-/
theorem exists_representing_fun_of_uniform_bound [IsVilenkinSeq m] (f : VilenkinMartingale m)
    {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ n x, ‖f n x‖ ≤ K) :
    ∃ g : VilenkinGroup m → ℂ, Measurable g ∧ (∀ x, ‖g x‖ ≤ K) ∧
      (f.IsRealValued → ∀ x, (g x).im = 0) ∧ (∀ n, vilenkinCondExp m n g = f n) ∧
      Filter.Tendsto (fun n ↦ eLpNorm (f n - g) 2 (vilenkinMeasure m)) Filter.atTop (𝓝 0) := by
  obtain ⟨g₀, hg₀_meas, _, hg₀_cond, hg₀_tend, _, _⟩ := exists_representing_fun_of_eLpNorm_two_bdd f
    ⟨ENNReal.ofReal K, ENNReal.ofReal_lt_top, fun n ↦ by
      simpa using eLpNorm_le_of_ae_bound (μ := vilenkinMeasure m) (p := 2)
        (f.measurable n).aestronglyMeasurable (Filter.Eventually.of_forall (hK n))⟩
  obtain ⟨ns, -, hns⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (OfNat.ofNat_ne_zero 2) hg₀_tend).exists_seq_tendsto_ae
  have hae_norm : ∀ᵐ x ∂vilenkinMeasure m, ‖g₀ x‖ ≤ K := hns.mono fun x hx ↦
    le_of_tendsto' ((continuous_norm.tendsto _).comp hx) fun k ↦ hK (ns k) x
  have hae_im : f.IsRealValued → ∀ᵐ x ∂vilenkinMeasure m, (g₀ x).im = 0 := fun hreal ↦
    hns.mono fun x hx ↦ tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp hx)
      (by
        have h0 : Filter.Tendsto (fun i ↦ (f (ns i) x).im) Filter.atTop (𝓝 0) := by
          simpa only [hreal (ns _) x] using (tendsto_const_nhds (x := (0 : ℝ)) (f := Filter.atTop))
        exact h0)
  classical
  by_cases hr : f.IsRealValued
  · let g₁ : VilenkinGroup m → ℂ := fun x ↦ ((g₀ x).re : ℂ)
    have hg₁_meas : Measurable g₁ :=
      Complex.continuous_ofReal.measurable.comp (Complex.continuous_re.measurable.comp hg₀_meas)
    have hg₁_ae : g₁ =ᵐ[vilenkinMeasure m] g₀ :=
      (hae_im hr).mono fun x hx ↦ Complex.ext rfl (by simp [g₁, hx])
    let S : Set (VilenkinGroup m) := {x | ‖g₁ x‖ ≤ K}
    have hg_ae : S.indicator g₁ =ᵐ[vilenkinMeasure m] g₀ := by
      filter_upwards [hg₁_ae, hae_norm] with x hx1 hx2
      have hxS : x ∈ S := by dsimp [S]; rwa [hx1]
      rw [Set.indicator_of_mem hxS, hx1]
    refine ⟨S.indicator g₁, hg₁_meas.indicator (measurableSet_le hg₁_meas.norm measurable_const),
      fun x ↦ ?_, fun _ x ↦ by by_cases hx : x ∈ S <;> simp [g₁, hx],
      fun n ↦ (vilenkinCondExp_congr_ae hg_ae n).trans (hg₀_cond n),
      hg₀_tend.congr fun n ↦ eLpNorm_congr_ae (Filter.EventuallyEq.rfl.sub hg_ae.symm)⟩
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]; exact hx
    · rw [Set.indicator_of_notMem hx, norm_zero]; exact hK0
  · let S : Set (VilenkinGroup m) := {x | ‖g₀ x‖ ≤ K}
    have hg_ae : S.indicator g₀ =ᵐ[vilenkinMeasure m] g₀ :=
      hae_norm.mono fun x hx ↦ Set.indicator_of_mem hx g₀
    refine ⟨S.indicator g₀, hg₀_meas.indicator (measurableSet_le hg₀_meas.norm measurable_const),
      fun x ↦ ?_, fun h ↦ (hr h).elim,
      fun n ↦ (vilenkinCondExp_congr_ae hg_ae n).trans (hg₀_cond n),
      hg₀_tend.congr fun n ↦ eLpNorm_congr_ae (Filter.EventuallyEq.rfl.sub hg_ae.symm)⟩
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]; exact hx
    · rw [Set.indicator_of_notMem hx, norm_zero]; exact hK0

/-- $L^\infty$ norm identity $\|g\|_{L^\infty(G_m)} = \sup_n \|f^{(n)}\|_{L^\infty(G_m)}$ for any
$L^\infty$-bounded martingale representation. -/
theorem eLpNorm_top_eq_iSup_of_representing [IsVilenkinSeq m] (f : VilenkinMartingale m)
    {g : VilenkinGroup m → ℂ} (hcond : ∀ n, vilenkinCondExp m n g = f n)
    (htend : Filter.Tendsto (fun n ↦ eLpNorm (f n - g) 2 (vilenkinMeasure m))
      Filter.atTop (𝓝 0)) :
    eLpNorm g ⊤ (vilenkinMeasure m) = ⨆ n, eLpNorm (f n) ⊤ (vilenkinMeasure m) :=
  le_antisymm (eLpNorm_le_of_tendstoInMeasure
    (Filter.Eventually.of_forall fun n ↦ le_iSup (fun k ↦ eLpNorm (f k) ⊤ (vilenkinMeasure m)) n)
    (tendstoInMeasure_of_tendsto_eLpNorm (OfNat.ofNat_ne_zero 2) htend)
    (fun n ↦ (f.measurable n).aestronglyMeasurable))
    (iSup_le fun n ↦ hcond n ▸ eLpNorm_vilenkinCondExp_top_le n g)

end MartingaleFourierAndRepr

/-! ### Maximal Function, Martingale Hardy Spaces $H_p(G_m)$, and Simple $p$-Atoms -/

/-- Maximal function $f^*(x) = \sup_{n \in \mathbb{N}} \|f^{(n)}(x)\|_e$ of a Vilenkin martingale.
-/
noncomputable def vilenkinMaximal (m : ℕ → ℕ) (f : VilenkinMartingale m)
    (x : VilenkinGroup m) : ℝ≥0∞ := ⨆ n : ℕ, ‖f n x‖ₑ
theorem vilenkinMaximal_def (m : ℕ → ℕ) (f : VilenkinMartingale m) (x : VilenkinGroup m) :
    vilenkinMaximal m f x = ⨆ n : ℕ, ‖f n x‖ₑ := by rfl

/-- Extended Hardy seminorm $\|f\|_{H_p(G_m)} = \|f^*\|_{L^p(G_m, \mu_m)} \in [0, \infty]$. -/
noncomputable def vilenkinHardyENorm (m : ℕ → ℕ) (p : ℝ) (f : VilenkinMartingale m) : ℝ≥0∞ :=
  eLpNorm (vilenkinMaximal m f) (ENNReal.ofReal p) (vilenkinMeasure m)
theorem vilenkinHardyENorm_def (m : ℕ → ℕ) (p : ℝ) (f : VilenkinMartingale m) :
    vilenkinHardyENorm m p f =
      eLpNorm (vilenkinMaximal m f) (ENNReal.ofReal p) (vilenkinMeasure m) := by rfl

/-- Real-valued Hardy quasinorm $\|f\|_{H_p(G_m)}$ of a Vilenkin martingale. -/
noncomputable def vilenkinHardyNorm (m : ℕ → ℕ) (p : ℝ) (f : VilenkinMartingale m) : ℝ :=
  (vilenkinHardyENorm m p f).toReal
theorem vilenkinHardyNorm_def (m : ℕ → ℕ) (p : ℝ) (f : VilenkinMartingale m) :
    vilenkinHardyNorm m p f = (vilenkinHardyENorm m p f).toReal := by rfl

/-- Membership in the Vilenkin martingale Hardy space $H_p(G_m)$ ($0 < p < \infty$). -/
def MemMartingaleHp (m : ℕ → ℕ) (f : VilenkinMartingale m) (p : ℝ) : Prop :=
  0 < p ∧ vilenkinHardyENorm m p f < ⊤
theorem memMartingaleHp_def (m : ℕ → ℕ) (f : VilenkinMartingale m) (p : ℝ) :
    MemMartingaleHp m f p = (0 < p ∧ vilenkinHardyENorm m p f < ⊤) := by rfl
@[simp, grind =] theorem memMartingaleHp_iff {m : ℕ → ℕ} {f : VilenkinMartingale m} {p : ℝ} :
    MemMartingaleHp m f p ↔ 0 < p ∧ vilenkinHardyENorm m p f < ⊤ := by rfl

section MaximalAndHardy
variable {m : ℕ → ℕ}

/-- `vilenkinMaximal m f` is Borel measurable on `VilenkinGroup m`. -/
@[fun_prop] theorem measurable_vilenkinMaximal (m : ℕ → ℕ) (f : VilenkinMartingale m) :
    Measurable (vilenkinMaximal m f) := .iSup fun n ↦ (f.measurable n).eNorm
/-- Pointwise domination $\|f^{(n)}(x)\|_e \le f^*(x)$. -/
theorem le_vilenkinMaximal (f : VilenkinMartingale m) (n : ℕ) (x : VilenkinGroup m) :
    ‖f n x‖ₑ ≤ vilenkinMaximal m f x := le_iSup (fun k ↦ ‖f k x‖ₑ) n
@[simp] theorem vilenkinMaximal_zero (x : VilenkinGroup m) :
    vilenkinMaximal m 0 x = 0 := by simp [vilenkinMaximal_def]
/-- Subadditivity $(f + g)^*(x) \le f^*(x) + g^*(x)$ of `vilenkinMaximal`. -/
theorem vilenkinMaximal_add_le [IsVilenkinSeq m] (f g : VilenkinMartingale m)
    (x : VilenkinGroup m) :
    vilenkinMaximal m (f + g) x ≤ vilenkinMaximal m f x + vilenkinMaximal m g x :=
  iSup_le fun n ↦ (eNorm_add_le (f n x) (g n x)).trans
    (add_le_add (le_vilenkinMaximal f n x) (le_vilenkinMaximal g n x))
@[simp] theorem vilenkinMaximal_neg (f : VilenkinMartingale m)
    (x : VilenkinGroup m) : vilenkinMaximal m (-f) x = vilenkinMaximal m f x := by
  simp [vilenkinMaximal_def]
/-- Positive homogeneity $(c \cdot f)^*(x) = \|c\|_e f^*(x)$ of `vilenkinMaximal`. -/
theorem vilenkinMaximal_smul (c : ℂ) (f : VilenkinMartingale m)
    (x : VilenkinGroup m) : vilenkinMaximal m (c • f) x = ‖c‖ₑ * vilenkinMaximal m f x := by
  simp_rw [vilenkinMaximal_def, VilenkinMartingale.smul_apply, eNorm_mul, ENNReal.mul_iSup]
/-- Maximal function formula $g^*(x) = \sup_n M_n \bigl\|\int_{I_n(x)} g\,d\mu_m\bigr\|_e$. -/
theorem vilenkinMaximal_ofIntegrable [IsVilenkinSeq m] {g : VilenkinGroup m → ℂ}
    (hg : Integrable g (vilenkinMeasure m)) (x : VilenkinGroup m) :
    vilenkinMaximal m (VilenkinMartingale.ofIntegrable m g hg) x =
      ⨆ n : ℕ, (vilenkinModulus m n : ℝ≥0∞) *
        ‖∫ t in vilenkinInterval m n x, g t ∂vilenkinMeasure m‖ₑ := by
  have hcast : ∀ n : ℕ, ‖(vilenkinModulus m n : ℂ)‖ₑ = (vilenkinModulus m n : ℝ≥0∞) := fun n ↦ by
    rw [← ofReal_norm, Complex.norm_natCast, ENNReal.ofReal_natCast]
  simp [vilenkinMaximal_def, vilenkinCondExp_def, eNorm_mul, hcast]

/-- Explicit Lebesgue integral formula for `vilenkinHardyENorm` when $0 < p$. -/
theorem vilenkinHardyENorm_eq_lintegral_rpow {p : ℝ} (hp : 0 < p) (f : VilenkinMartingale m) :
    vilenkinHardyENorm m p f =
      (∫⁻ x, vilenkinMaximal m f x ^ p ∂vilenkinMeasure m) ^ (1 / p) := by
  rw [vilenkinHardyENorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal
    (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top
    (measurable_vilenkinMaximal m f).aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]; simp
private lemma rpow_p_vilenkinHardyENorm {p : ℝ} (hp : 0 < p) (f : VilenkinMartingale m) :
    vilenkinHardyENorm m p f ^ p = ∫⁻ x, vilenkinMaximal m f x ^ p ∂vilenkinMeasure m := by
  rw [vilenkinHardyENorm_eq_lintegral_rpow hp f, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne',
    ENNReal.rpow_one]
@[simp] theorem vilenkinHardyENorm_zero (p : ℝ) :
    vilenkinHardyENorm m p (0 : VilenkinMartingale m) = 0 := by
  simp [vilenkinHardyENorm_def, funext vilenkinMaximal_zero]
/-- Scalar homogeneity $\|c \cdot f\|_{H_p} = \|c\|_e \|f\|_{H_p}$ for $0 < p$. -/
theorem vilenkinHardyENorm_smul {p : ℝ} (hp : 0 < p) (c : ℂ)
    (f : VilenkinMartingale m) :
    vilenkinHardyENorm m p (c • f) = ‖c‖ₑ * vilenkinHardyENorm m p f := by
  rw [vilenkinHardyENorm_eq_lintegral_rpow hp, vilenkinHardyENorm_eq_lintegral_rpow hp]
  simp_rw [vilenkinMaximal_smul, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  rw [lintegral_const_mul _ ((measurable_vilenkinMaximal m f).pow_const p),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp.ne', ENNReal.rpow_one]
/-- $p$-subadditivity $\|f + g\|_{H_p}^p \le \|f\|_{H_p}^p + \|g\|_{H_p}^p$ for $0 < p \le 1$. -/
theorem rpow_p_vilenkinHardyENorm_add_le [IsVilenkinSeq m] {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (f g : VilenkinMartingale m) :
    vilenkinHardyENorm m p (f + g) ^ p ≤
      vilenkinHardyENorm m p f ^ p + vilenkinHardyENorm m p g ^ p := by
  rw [rpow_p_vilenkinHardyENorm hp, rpow_p_vilenkinHardyENorm hp, rpow_p_vilenkinHardyENorm hp,
    ← lintegral_add_left ((measurable_vilenkinMaximal m f).pow_const p)]
  exact lintegral_mono fun x ↦ (ENNReal.rpow_le_rpow (vilenkinMaximal_add_le f g x) hp.le).trans
    (ENNReal.rpow_add_le_add_rpow _ _ hp.le hp1)

/-- The zero martingale belongs to $H_p(G_m)$ for every $0 < p$. -/
theorem MemMartingaleHp.zero {p : ℝ} (hp : 0 < p) :
    MemMartingaleHp m 0 p := ⟨hp, by simp⟩
/-- Closure of $H_p(G_m)$ under complex scalar multiplication. -/
theorem MemMartingaleHp.smul {f : VilenkinMartingale m} {p : ℝ}
    (hf : MemMartingaleHp m f p) (c : ℂ) : MemMartingaleHp m (c • f) p :=
  ⟨hf.1, by rw [vilenkinHardyENorm_smul hf.1]; exact ENNReal.mul_lt_top eNorm_lt_top hf.2⟩
/-- Closure of $H_p(G_m)$ under real scalar multiplication. -/
theorem MemMartingaleHp.real_smul {f : VilenkinMartingale m} {p : ℝ}
    (hf : MemMartingaleHp m f p) (r : ℝ) : MemMartingaleHp m (r • f) p := by
  rw [show (r • f : VilenkinMartingale m) = (r : ℂ) • f from
    VilenkinMartingale.ext_apply fun _ _ ↦ Complex.real_smul]
  exact hf.smul (r : ℂ)
/-- Closure of $H_p(G_m)$ under addition for all $0 < p < \infty$. -/
theorem MemMartingaleHp.add [IsVilenkinSeq m] {f g : VilenkinMartingale m} {p : ℝ}
    (hf : MemMartingaleHp m f p) (hg : MemMartingaleHp m g p) :
    MemMartingaleHp m (f + g) p := by
  obtain ⟨hp, hflt⟩ := hf; refine ⟨hp, ?_⟩; rw [vilenkinHardyENorm_eq_lintegral_rpow hp]
  have hpoint : ∀ x, vilenkinMaximal m (f + g) x ^ p ≤
      (2 : ℝ≥0∞) ^ p * vilenkinMaximal m f x ^ p +
        (2 : ℝ≥0∞) ^ p * vilenkinMaximal m g x ^ p := fun x ↦ by
    have h2 : vilenkinMaximal m (f + g) x ≤
        2 * max (vilenkinMaximal m f x) (vilenkinMaximal m g x) :=
      (vilenkinMaximal_add_le f g x).trans
        (by rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _))
    refine (ENNReal.rpow_le_rpow h2 hp.le).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← mul_add]; gcongr
    rcases le_total (vilenkinMaximal m f x) (vilenkinMaximal m g x) with hle | hle
    · rw [max_eq_right hle]; exact le_add_self
    · rw [max_eq_left hle]; exact self_le_add_right _ _
  have hlt_f : ∫⁻ x, vilenkinMaximal m f x ^ p ∂vilenkinMeasure m < ⊤ := by
    rw [← rpow_p_vilenkinHardyENorm hp]; exact ENNReal.rpow_lt_top_of_nonneg hp.le hflt.ne
  have hlt_g : ∫⁻ x, vilenkinMaximal m g x ^ p ∂vilenkinMeasure m < ⊤ := by
    rw [← rpow_p_vilenkinHardyENorm hp]; exact ENNReal.rpow_lt_top_of_nonneg hp.le hg.2.ne
  have h2_lt : (2 : ℝ≥0∞) ^ p < ⊤ := ENNReal.rpow_lt_top_of_nonneg hp.le ENNReal.ofNat_ne_top
  have hsum_lt : ∫⁻ x, vilenkinMaximal m (f + g) x ^ p ∂vilenkinMeasure m < ⊤ := by
    refine (lintegral_mono hpoint).trans_lt ?_
    rw [lintegral_add_left (((measurable_vilenkinMaximal m f).pow_const p).const_mul _),
      lintegral_const_mul _ ((measurable_vilenkinMaximal m f).pow_const p),
      lintegral_const_mul _ ((measurable_vilenkinMaximal m g).pow_const p)]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top h2_lt hlt_f, ENNReal.mul_lt_top h2_lt hlt_g⟩
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hsum_lt.ne

end MaximalAndHardy

/-- A Borel function $a : G_m \to \mathbb{C}$ is a zero-mean simple $p$-atom supported on $I_N(z)$
if $\mathrm{supp}(a) \subseteq I_N(z)$, $\int_{I_N(z)} a\,d\mu_m = 0$, and
$\|a\|_{L^\infty} \le \mu_m(I_N(z))^{-1/p}$. -/
def IsZeroMeanSimpleAtomOn (m : ℕ → ℕ) (p : ℝ) (N : ℕ) (z : VilenkinGroup m)
    (a : VilenkinGroup m → ℂ) : Prop :=
  Measurable a ∧ Function.support a ⊆ vilenkinInterval m N z ∧
    ∫ x in vilenkinInterval m N z, a x ∂vilenkinMeasure m = 0 ∧
    eLpNorm a ⊤ (vilenkinMeasure m) ≤
      ENNReal.ofReal (((vilenkinMeasure m).real (vilenkinInterval m N z)) ^ (-1 / p))
theorem isZeroMeanSimpleAtomOn_def (m : ℕ → ℕ) (p : ℝ) (N : ℕ) (z : VilenkinGroup m)
    (a : VilenkinGroup m → ℂ) : IsZeroMeanSimpleAtomOn m p N z a =
      (Measurable a ∧ Function.support a ⊆ vilenkinInterval m N z ∧
        ∫ x in vilenkinInterval m N z, a x ∂vilenkinMeasure m = 0 ∧
        eLpNorm a ⊤ (vilenkinMeasure m) ≤
          ENNReal.ofReal (((vilenkinMeasure m).real (vilenkinInterval m N z)) ^ (-1 / p))) := by rfl
@[grind =] theorem isZeroMeanSimpleAtomOn_iff {m : ℕ → ℕ} {p : ℝ} {N : ℕ}
    {z : VilenkinGroup m} {a : VilenkinGroup m → ℂ} :
    IsZeroMeanSimpleAtomOn m p N z a ↔
      Measurable a ∧ Function.support a ⊆ vilenkinInterval m N z ∧
        ∫ x in vilenkinInterval m N z, a x ∂vilenkinMeasure m = 0 ∧
        eLpNorm a ⊤ (vilenkinMeasure m) ≤
          ENNReal.ofReal (((vilenkinMeasure m).real (vilenkinInterval m N z)) ^ (-1 / p)) := by rfl

/-- Zero-mean simple $p$-atom on `VilenkinGroup m` supported on some Vilenkin interval $I_N(z)$. -/
def IsZeroMeanSimpleAtom (m : ℕ → ℕ) (p : ℝ) (a : VilenkinGroup m → ℂ) : Prop :=
  ∃ N z, IsZeroMeanSimpleAtomOn m p N z a
theorem isZeroMeanSimpleAtom_def (m : ℕ → ℕ) (p : ℝ) (a : VilenkinGroup m → ℂ) :
    IsZeroMeanSimpleAtom m p a = ∃ N z, IsZeroMeanSimpleAtomOn m p N z a := by rfl
@[grind =] theorem isZeroMeanSimpleAtom_iff {m : ℕ → ℕ} {p : ℝ}
    {a : VilenkinGroup m → ℂ} :
    IsZeroMeanSimpleAtom m p a ↔ ∃ N z, IsZeroMeanSimpleAtomOn m p N z a := by rfl

/-- General simple $p$-atom on `VilenkinGroup m`: a zero-mean simple $p$-atom or a constant $|c| \le
1$. -/
def IsSimpleAtom (m : ℕ → ℕ) (p : ℝ) (a : VilenkinGroup m → ℂ) : Prop :=
  IsZeroMeanSimpleAtom m p a ∨ ∃ c : ℂ, ‖c‖ ≤ 1 ∧ a = fun _ ↦ c
theorem isSimpleAtom_def (m : ℕ → ℕ) (p : ℝ) (a : VilenkinGroup m → ℂ) :
    IsSimpleAtom m p a = (IsZeroMeanSimpleAtom m p a ∨ ∃ c : ℂ, ‖c‖ ≤ 1 ∧ a = fun _ ↦ c) := by rfl
@[grind =] theorem isSimpleAtom_iff {m : ℕ → ℕ} {p : ℝ} {a : VilenkinGroup m → ℂ} :
    IsSimpleAtom m p a ↔ IsZeroMeanSimpleAtom m p a ∨ ∃ c : ℂ, ‖c‖ ≤ 1 ∧ a = fun _ ↦ c := by rfl

section SimpleAtoms
variable {m : ℕ → ℕ}

private lemma measureReal_vilenkinInterval_rpow_neg_inv [IsVilenkinSeq m] (p : ℝ) (N : ℕ)
    (z : VilenkinGroup m) :
    ((vilenkinMeasure m).real (vilenkinInterval m N z)) ^ (-1 / p) =
      (vilenkinModulus m N : ℝ) ^ (1 / p) := by
  rw [measureReal_vilenkinInterval, neg_div, Real.inv_rpow (Nat.cast_nonneg _),
    Real.rpow_neg (Nat.cast_nonneg _), inv_inv]

/-- Pointwise constructor for `IsZeroMeanSimpleAtomOn` via $\|a(x)\| \le M_N^{1/p}$. -/
theorem IsZeroMeanSimpleAtomOn.of_pointwise [IsVilenkinSeq m] {p : ℝ} {N : ℕ}
    {z : VilenkinGroup m} {a : VilenkinGroup m → ℂ} (hmeas : Measurable a)
    (hsupp : Function.support a ⊆ vilenkinInterval m N z)
    (hint : ∫ x in vilenkinInterval m N z, a x ∂vilenkinMeasure m = 0)
    (hbdd : ∀ x, ‖a x‖ ≤ (vilenkinModulus m N : ℝ) ^ (1 / p)) :
    IsZeroMeanSimpleAtomOn m p N z a :=
  ⟨hmeas, hsupp, hint, by
    rw [measureReal_vilenkinInterval_rpow_neg_inv]
    simpa using eLpNorm_le_of_ae_bound (μ := vilenkinMeasure m) (p := ⊤)
      hmeas.aestronglyMeasurable (Filter.Eventually.of_forall hbdd)⟩
/-- Every zero-mean simple $p$-atom on $I_N(z)$ belongs to $L^\infty(G_m, \mu_m)$. -/
theorem IsZeroMeanSimpleAtomOn.memLp_top {p : ℝ} {N : ℕ} {z : VilenkinGroup m}
    {a : VilenkinGroup m → ℂ} (ha : IsZeroMeanSimpleAtomOn m p N z a) :
    MemLp a ⊤ (vilenkinMeasure m) :=
  (memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero).2 (ha.2.2.2.trans_lt ENNReal.ofReal_lt_top)
/-- Every zero-mean simple $p$-atom on $I_N(z)$ is Haar integrable on `VilenkinGroup m`. -/
theorem IsZeroMeanSimpleAtomOn.integrable [IsVilenkinSeq m] {p : ℝ} {N : ℕ}
    {z : VilenkinGroup m} {a : VilenkinGroup m → ℂ} (ha : IsZeroMeanSimpleAtomOn m p N z a) :
    Integrable a (vilenkinMeasure m) :=
  memLp_one_iff_integrable.1 (ha.memLp_top.mono_exponent le_top)
/-- Every general simple $p$-atom on `VilenkinGroup m` is Haar integrable. -/
theorem IsSimpleAtom.integrable [IsVilenkinSeq m] {p : ℝ} {a : VilenkinGroup m → ℂ}
    (ha : IsSimpleAtom m p a) : Integrable a (vilenkinMeasure m) :=
  ha.elim (fun ⟨_, _, ha₀⟩ ↦ ha₀.integrable) (fun ⟨c, _, h⟩ ↦ h ▸ integrable_const c)
/-- Full-space vanishing $\int_{G_m} a\,d\mu_m = 0$ of any zero-mean simple $p$-atom. -/
theorem IsZeroMeanSimpleAtomOn.integral_eq_zero {p : ℝ} {N : ℕ} {z : VilenkinGroup m}
    {a : VilenkinGroup m → ℂ} (ha : IsZeroMeanSimpleAtomOn m p N z a) :
    ∫ x, a x ∂vilenkinMeasure m = 0 := by
  rw [← Set.indicator_eq_self.2 ha.2.1, integral_indicator (measurableSet_vilenkinInterval N z),
    ha.2.2.1]
/-- Low-frequency Fourier vanishing: $\widehat{a}(i) = 0$ for $i < M_N$. -/
theorem IsZeroMeanSimpleAtomOn.vilenkinFourierCoeff_eq_zero_of_lt [IsVilenkinSeq m] {p : ℝ}
    {N i : ℕ} {z : VilenkinGroup m} {a : VilenkinGroup m → ℂ}
    (ha : IsZeroMeanSimpleAtomOn m p N z a) (hi : i < vilenkinModulus m N) :
    vilenkinFourierCoeff m a i = 0 := by
  have hsupp : (vilenkinInterval m N z).indicator
      (fun x ↦ a x * star (vilenkinChar m i x)) = fun x ↦ a x * star (vilenkinChar m i x) :=
    Set.indicator_eq_self.2 fun x hx ↦ ha.2.1 fun hax ↦ hx (by simp [hax])
  rw [vilenkinFourierCoeff_def, ← hsupp, integral_indicator (measurableSet_vilenkinInterval N z),
    setIntegral_congr_fun (measurableSet_vilenkinInterval N z)
      (g := fun x ↦ a x * star (vilenkinChar m i z)) fun x hx ↦ by
        dsimp only; rw [vilenkinChar_eq_of_mem_vilenkinInterval hi hx],
    integral_mul_const, ha.2.2.1, zero_mul]
/-- Partial-sum vanishing $S_n a(x) = 0$ for all $n \le M_N$ and $x \in G_m$. -/
theorem IsZeroMeanSimpleAtomOn.vilenkinPartialSum_eq_zero_of_le [IsVilenkinSeq m] {p : ℝ}
    {N n : ℕ} {z : VilenkinGroup m} {a : VilenkinGroup m → ℂ}
    (ha : IsZeroMeanSimpleAtomOn m p N z a) (hn : n ≤ vilenkinModulus m N)
    (x : VilenkinGroup m) : vilenkinPartialSum m n a x = 0 := by
  rw [vilenkinPartialSum_def]; exact Finset.sum_eq_zero fun i hi ↦ by
    rw [ha.vilenkinFourierCoeff_eq_zero_of_lt ((Finset.mem_range.1 hi).trans_le hn), zero_mul]
/-- Coarse-level conditional expectation vanishing $E_n a(x) = 0$ for $n \le N$. -/
theorem IsZeroMeanSimpleAtomOn.vilenkinCondExp_eq_zero_of_le [IsVilenkinSeq m] {p : ℝ}
    {N n : ℕ} {z : VilenkinGroup m} {a : VilenkinGroup m → ℂ}
    (ha : IsZeroMeanSimpleAtomOn m p N z a) (hn : n ≤ N) (x : VilenkinGroup m) :
    vilenkinCondExp m n a x = 0 := by
  rw [vilenkinCondExp_eq_vilenkinPartialSum_vilenkinModulus ha.integrable n x]
  exact ha.vilenkinPartialSum_eq_zero_of_le (vilenkinModulus_mono hn) x

/-- Sharpness of index $M_N$: $a(x) = M_N^{1/p} r_N(x) \mathbf{1}_{I_N(z)}(x)$ is a zero-mean
simple $p$-atom on $I_N(z)$ whose $(M_N + 1)$-st partial sum $S_{M_N + 1} a$ is nonzero. -/
theorem exists_isZeroMeanSimpleAtomOn_vilenkinPartialSum_succ_ne_zero [IsVilenkinSeq m] (p : ℝ)
    (N : ℕ) (z : VilenkinGroup m) :
    ∃ a : VilenkinGroup m → ℂ, IsZeroMeanSimpleAtomOn m p N z a ∧
      vilenkinPartialSum m (vilenkinModulus m N + 1) a ≠ 0 := by
  let cR : ℝ := (vilenkinModulus m N : ℝ) ^ (1 / p)
  have hcR_pos : 0 < cR := Real.rpow_pos_of_pos (Nat.cast_pos.2 (vilenkinModulus_pos N)) _
  let a : VilenkinGroup m → ℂ :=
    (vilenkinInterval m N z).indicator fun x ↦ (cR : ℂ) * vilenkinRademacher m N x
  have hMN_ne : (vilenkinModulus m N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (vilenkinModulus_ne_zero N)
  have hrad_int : ∫ x in vilenkinInterval m N z, vilenkinRademacher m N x ∂vilenkinMeasure m = 0 :=
    mul_left_cancel₀ hMN_ne <| by
      simp_rw [← vilenkinChar_vilenkinModulus N]
      rw [← vilenkinPartialSum_vilenkinModulus (integrable_vilenkinChar _) N z, mul_zero,
        vilenkinPartialSum_def]
      exact Finset.sum_eq_zero fun i hi ↦ by
        rw [vilenkinFourierCoeff_vilenkinChar]; simp [(Finset.mem_range.1 hi).ne']
  have ha_atom : IsZeroMeanSimpleAtomOn m p N z a := by
    refine IsZeroMeanSimpleAtomOn.of_pointwise
      (((measurable_vilenkinRademacher m N).const_mul (cR : ℂ)).indicator
        (measurableSet_vilenkinInterval N z)) Set.support_indicator_subset ?_ fun x ↦ ?_
    · rw [setIntegral_congr_fun (measurableSet_vilenkinInterval N z)
        (fun x hx ↦ Set.indicator_of_mem hx _), integral_const_mul, hrad_int, mul_zero]
    · dsimp only [a]; by_cases hx : x ∈ vilenkinInterval m N z
      · rw [Set.indicator_of_mem hx, norm_mul, norm_vilenkinRademacher, mul_one,
          Complex.norm_real, Real.norm_of_nonneg hcR_pos.le]
      · rw [Set.indicator_of_notMem hx, norm_zero]; exact hcR_pos.le
  refine ⟨a, ha_atom, fun hzero ↦ ?_⟩
  have h0 : vilenkinPartialSum m (vilenkinModulus m N + 1) a 0 = 0 := congrFun hzero 0
  rw [vilenkinPartialSum_succ, ha_atom.vilenkinPartialSum_eq_zero_of_le le_rfl 0, zero_add,
    vilenkinChar_apply_zero, mul_one, vilenkinFourierCoeff_def,
    show (fun x ↦ a x * star (vilenkinChar m (vilenkinModulus m N) x)) =
      (vilenkinInterval m N z).indicator fun _ ↦ (cR : ℂ) from funext fun x ↦ by
        by_cases hx : x ∈ vilenkinInterval m N z
        · simp only [a, Set.indicator_of_mem hx, vilenkinChar_vilenkinModulus, mul_assoc]
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            norm_vilenkinRademacher, one_pow, Complex.ofReal_one, mul_one]
        · simp [a, Set.indicator_of_notMem hx],
    integral_indicator (measurableSet_vilenkinInterval N z), setIntegral_const,
    Complex.real_smul, measureReal_vilenkinInterval] at h0
  exact mul_ne_zero (Complex.ofReal_ne_zero.2
    (inv_ne_zero (Nat.cast_ne_zero.2 (vilenkinModulus_ne_zero N))))
    (Complex.ofReal_ne_zero.2 hcR_pos.ne') h0

/-- Uniform $H_p(G_m)$ bound $\|a\|_{H_p(G_m)} \le 1$ for every general simple $p$-atom ($p > 0$).
-/
theorem IsSimpleAtom.vilenkinHardyENorm_le_one [IsVilenkinSeq m] {p : ℝ} (hp : 0 < p)
    {a : VilenkinGroup m → ℂ} (ha : IsSimpleAtom m p a) :
    vilenkinHardyENorm m p (VilenkinMartingale.ofIntegrable m a ha.integrable) ≤ 1 := by
  let fa := VilenkinMartingale.ofIntegrable m a ha.integrable
  suffices hpow : vilenkinHardyENorm m p fa ^ p ≤ 1 by
    have h1 := ENNReal.rpow_le_rpow hpow (one_div_nonneg.2 hp.le)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one, ENNReal.one_rpow] at h1
  rw [rpow_p_vilenkinHardyENorm hp]
  rcases ha with ⟨N, z, ha₀⟩ | ⟨c, hc, rfl⟩
  · have hmax_out : ∀ x ∉ vilenkinInterval m N z, vilenkinMaximal m fa x ^ p = 0 := fun x hx ↦ by
      have hmax0 : vilenkinMaximal m fa x = 0 := le_antisymm (iSup_le fun n ↦ by
        rcases le_or_gt n N with hn | hn
        · simp [fa, ha₀.vilenkinCondExp_eq_zero_of_le hn x]
        · have hdisj : Disjoint (vilenkinInterval m N z) (vilenkinInterval m n x) :=
            (vilenkinInterval_subset_or_disjoint_of_le hn.le z x).resolve_left fun hsub ↦
              hx (hsub (self_mem_vilenkinInterval n x))
          have h0 : Set.EqOn a 0 (vilenkinInterval m n x) := fun t ht ↦
            Function.notMem_support.1 fun hsupp ↦ Set.disjoint_left.1 hdisj (ha₀.2.1 hsupp) ht
          simp [fa, vilenkinCondExp_def,
            setIntegral_congr_fun (measurableSet_vilenkinInterval n x) h0]) bot_le
      rw [hmax0, ENNReal.zero_rpow_of_pos hp]
    have hmax_le : ∀ x, vilenkinMaximal m fa x ≤
        ENNReal.ofReal ((vilenkinModulus m N : ℝ) ^ (1 / p)) := fun x ↦ iSup_le fun n ↦ by
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal
        ((norm_vilenkinCondExp_le_eLpNorm_top ha₀.memLp_top n x).trans ?_)
      have htop := ENNReal.toReal_mono ENNReal.ofReal_ne_top ha₀.2.2.2
      rwa [measureReal_vilenkinInterval_rpow_neg_inv, ENNReal.toReal_ofReal (by positivity)] at htop
    rw [← setLIntegral_eq_of_support_subset (s := vilenkinInterval m N z)
      (fun x hx ↦ by by_contra hnot; exact hx (hmax_out x hnot))]
    refine (setLIntegral_mono' (measurableSet_vilenkinInterval N z) fun x _ ↦
      ENNReal.rpow_le_rpow (hmax_le x) hp.le).trans ?_
    rw [setLIntegral_const, vilenkinMeasure_vilenkinInterval,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le, ← Real.rpow_mul (Nat.cast_nonneg _),
      one_div_mul_cancel hp.ne', Real.rpow_one, ENNReal.ofReal_natCast,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 (vilenkinModulus_ne_zero N))
        (ENNReal.natCast_ne_top _)]
  · refine (lintegral_mono (g := fun _ ↦ (1 : ℝ≥0∞)) fun x ↦ ?_).trans (by simp)
    refine (ENNReal.rpow_le_rpow (iSup_le fun n ↦ ?_) hp.le).trans_eq (ENNReal.one_rpow p)
    simp only [fa, VilenkinMartingale.ofIntegrable_apply, vilenkinCondExp_const, ← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal hc).trans_eq ENNReal.ofReal_one

/-- Every general simple $p$-atom generates an $H_p(G_m)$ martingale ($p > 0$). -/
theorem IsSimpleAtom.memMartingaleHp [IsVilenkinSeq m] {p : ℝ} (hp : 0 < p)
    {a : VilenkinGroup m → ℂ} (ha : IsSimpleAtom m p a) :
    MemMartingaleHp m (VilenkinMartingale.ofIntegrable m a ha.integrable) p :=
  ⟨hp, (ha.vilenkinHardyENorm_le_one hp).trans_lt ENNReal.one_lt_top⟩
/-- Real-valued Hardy quasinorm bound $\|a\|_{H_p(G_m)} \le 1$ for every general simple $p$-atom. -/
theorem IsSimpleAtom.vilenkinHardyNorm_le_one [IsVilenkinSeq m] {p : ℝ} (hp : 0 < p)
    {a : VilenkinGroup m → ℂ} (ha : IsSimpleAtom m p a) :
    vilenkinHardyNorm m p (VilenkinMartingale.ofIntegrable m a ha.integrable) ≤ 1 := by
  simpa [vilenkinHardyNorm_def] using
    ENNReal.toReal_mono ENNReal.one_ne_top (ha.vilenkinHardyENorm_le_one hp)

end SimpleAtoms

end

end PaperLib.VilenkinSystem
