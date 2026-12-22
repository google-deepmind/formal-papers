module

public import PaperLib.LinearAlgebra.QuantumInformation.SpinChain.Dynamics
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# One-Dimensional Nearest-Neighbor Lieb–Robinson Bounds

This module specializes time-dependent spin-chain dynamics to one-dimensional nearest-neighbor
chains (`NearestNeighborChain`), establishes the exact field-removal unitary transformation
(`fieldRemovalUnitary`), proves the local integral inequality (`lrRevWeight_succ_le_integral`),
and derives the factorial and exponential Lieb–Robinson bounds (`liebRobinson_factorial`,
`liebRobinson_exp`) as well as the linear-response commutator bound (`liebRobinson_linearResponse`).

## Main definitions

- `PaperLib.QuantumInformation.geSites`, `PaperLib.QuantumInformation.leSites`,
  `PaperLib.QuantumInformation.ltSites`: interval site subsets $\{i \in \mathrm{Fin}\,N \mid k \le
  i\}$, $\{i \mid i \le k\}$, and $\{i \mid i < k\}$.
- `PaperLib.QuantumInformation.lrWeight`, `PaperLib.QuantumInformation.lrRevWeight`: operator-norm
  spread weights $f_x(k, t) = \lVert \mathcal{P}_{\ge k}(\alpha_H(t)(A_x)) \rVert$ and the
  horizon-$T$ reversed weight
  $f_{x,T}(k, s) = \lVert \mathcal{P}_{\ge k}(\mathcal{U}_{H_{\mathrm{rev}}}(s, 0)(A_x)) \rVert$.
- `PaperLib.QuantumInformation.NearestNeighborChain`: $N$-site $d$-state nearest-neighbor chain
  with continuous self-adjoint bond interactions $\lVert H_{j,j+1}(t) \rVert \le J$ and static
  on-site fields $-\sum_j h_j \iota_j(\hat{s}_j)$.
- `PaperLib.QuantumInformation.NearestNeighborChain.fieldRemovalUnitary`: product unitary
  $W(t) = \prod_j \exp(i h_j t \iota_j(\hat{s}_j))$ removing all static on-site fields.

## Main results

- `PaperLib.QuantumInformation.NearestNeighborChain.lrRevWeight_succ_le_integral`,
  `PaperLib.QuantumInformation.NearestNeighborChain.lrWeight_succ_le_integral_of_const`: local
  integral step $f_{x,T}(j+1, s) \le 4J \int_0^s f_{x,T}(k, u)\,\mathrm{d}u$.
- `PaperLib.QuantumInformation.nested_integral_factorial_bound`,
  `PaperLib.QuantumInformation.pow_div_factorial_le_exp_mul_sub`: nested Gronwall-factorial
  induction and exponential light-cone estimate.
- `PaperLib.QuantumInformation.liebRobinson_factorial`,
  `PaperLib.QuantumInformation.liebRobinson_exp`,
  `PaperLib.QuantumInformation.liebRobinson_linearResponse`: conventional Lieb–Robinson bounds with
  velocity $v_{\mathrm{LR}} = 4eJ$.
- `PaperLib.QuantumInformation.exists_nonvacuous_nearestNeighborChain`: concrete 4-site qubit chain
  witness verifying non-triviality and non-commuting local evolution.

## References

- E. H. Lieb and D. W. Robinson, *The finite group velocity of quantum spin systems*,
  Comm. Math. Phys. **28** (1972), 251–257. DOI: `10.1007/bf01645779`.
- B. Nachtergaele and R. Sims, *Lieb–Robinson bounds and the exponential clustering theorem*,
  Comm. Math. Phys. **265** (2006), 119–130. DOI: `10.1007/s00220-006-1556-1`.
- S. Bravyi, M. B. Hastings, and F. Verstraete, *Lieb–Robinson bounds and the generation of
  correlations and topological quantum order*, Phys. Rev. Lett. **97** (2006), 050401.
  DOI: `10.1103/physrevlett.97.050401`.
* Christopher L. Baldwin, *Sub-ballistic operator growth in spin chains with heavy-tailed random
  fields*, arXiv:2409.17242 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators InnerProductSpace
open MeasureTheory intervalIntegral

namespace PaperLib.QuantumInformation

section SiteIntervals

/-- Sites $i \in \mathrm{Fin}\,N$ with integer coordinate $k \le i$. -/
@[expose] def geSites (N : ℕ) (k : ℤ) : Finset (Fin N) :=
  Finset.univ.filter fun i : Fin N ↦ k ≤ (i : ℤ)

/-- Sites $i \in \mathrm{Fin}\,N$ with integer coordinate $i \le k$. -/
@[expose] def leSites (N : ℕ) (k : ℤ) : Finset (Fin N) :=
  Finset.univ.filter fun i : Fin N ↦ (i : ℤ) ≤ k

/-- Sites $i \in \mathrm{Fin}\,N$ with integer coordinate $i < k$. -/
@[expose] def ltSites (N : ℕ) (k : ℤ) : Finset (Fin N) :=
  Finset.univ.filter fun i : Fin N ↦ (i : ℤ) < k

lemma geSites_def (N : ℕ) (k : ℤ) :
    geSites N k = Finset.univ.filter fun i : Fin N ↦ k ≤ (i : ℤ) :=
  rfl

lemma leSites_def (N : ℕ) (k : ℤ) :
    leSites N k = Finset.univ.filter fun i : Fin N ↦ (i : ℤ) ≤ k :=
  rfl

lemma ltSites_def (N : ℕ) (k : ℤ) :
    ltSites N k = Finset.univ.filter fun i : Fin N ↦ (i : ℤ) < k :=
  rfl

@[simp, grind =]
lemma mem_geSites {N : ℕ} {k : ℤ} {i : Fin N} :
    i ∈ geSites N k ↔ k ≤ (i : ℤ) := by
  simp [geSites]

@[simp, grind =]
lemma mem_leSites {N : ℕ} {k : ℤ} {i : Fin N} :
    i ∈ leSites N k ↔ (i : ℤ) ≤ k := by
  simp [leSites]

@[simp, grind =]
lemma mem_ltSites {N : ℕ} {k : ℤ} {i : Fin N} :
    i ∈ ltSites N k ↔ (i : ℤ) < k := by
  simp [ltSites]

lemma geSites_mono {N : ℕ} {k₁ k₂ : ℤ} (h : k₁ ≤ k₂) :
    geSites N k₂ ⊆ geSites N k₁ := by
  intro i hi
  rw [mem_geSites] at hi ⊢
  omega

lemma leSites_mono {N : ℕ} {k₁ k₂ : ℤ} (h : k₁ ≤ k₂) :
    leSites N k₁ ⊆ leSites N k₂ := by
  intro i hi
  rw [mem_leSites] at hi ⊢
  omega

lemma ltSites_subset_leSites {N : ℕ} (k : ℤ) :
    ltSites N k ⊆ leSites N k := by
  intro i hi
  rw [mem_ltSites] at hi
  rw [mem_leSites]
  omega

lemma sdiff_geSites_succ {N : ℕ} (j : ℤ) :
    Finset.univ \ geSites N (j + 1) = leSites N j := by
  ext i
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_geSites, mem_leSites]
  omega

lemma disjoint_singleton_geSites {N : ℕ} {x : Fin N} {k : ℤ} (hx : (x : ℤ) < k) :
    Disjoint (geSites N k) ({x} : Finset (Fin N)) := by
  rw [Finset.disjoint_singleton_right, mem_geSites]
  omega

lemma disjoint_leSites_geSites {N : ℕ} {j₁ j₂ : ℤ} (hj : j₁ < j₂) :
    Disjoint (leSites N j₁) (geSites N j₂) := by
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  rw [mem_leSites] at hi₁
  rw [mem_geSites] at hi₂
  omega

end SiteIntervals

section SpreadWeights

/-- Lieb–Robinson spread weight $f_x(k, t) := \lVert \mathcal{P}_{\ge k}(\alpha_H(t)(A)) \rVert$. -/
@[expose] noncomputable def lrWeight {N d : ℕ} (H : ℝ → SpinChainOp N d) (A : SpinChainOp N d)
    (k : ℤ) (t : ℝ) : ℝ :=
  ‖projSuperop (geSites N k) (heisenbergEvol H t A)‖

/-- Horizon-$T$ time-reversed Lieb–Robinson spread weight
$f_{x,T}(k, s) := \lVert \mathcal{P}_{\ge k}(\mathcal{U}_{H^{(T)}_{\mathrm{rev}}}(s, 0)(A))
\rVert$. -/
@[expose] noncomputable def lrRevWeight {N d : ℕ} (H : ℝ → SpinChainOp N d) (T : ℝ)
    (A : SpinChainOp N d) (k : ℤ) (s : ℝ) : ℝ :=
  ‖projSuperop (geSites N k) (superProp (fun u ↦ H (T - u)) s 0 A)‖

lemma lrWeight_def {N d : ℕ} (H : ℝ → SpinChainOp N d) (A : SpinChainOp N d)
    (k : ℤ) (t : ℝ) :
    lrWeight H A k t = ‖projSuperop (geSites N k) (heisenbergEvol H t A)‖ :=
  rfl

lemma lrRevWeight_def {N d : ℕ} (H : ℝ → SpinChainOp N d) (T : ℝ)
    (A : SpinChainOp N d) (k : ℤ) (s : ℝ) :
    lrRevWeight H T A k s = ‖projSuperop (geSites N k) (superProp (fun u ↦ H (T - u)) s 0 A)‖ :=
  rfl

lemma lrWeight_nonneg {N d : ℕ} (H : ℝ → SpinChainOp N d) (A : SpinChainOp N d)
    (k : ℤ) (t : ℝ) :
    0 ≤ lrWeight H A k t :=
  norm_nonneg _

lemma lrRevWeight_nonneg {N d : ℕ} (H : ℝ → SpinChainOp N d) (T : ℝ)
    (A : SpinChainOp N d) (k : ℤ) (s : ℝ) :
    0 ≤ lrRevWeight H T A k s :=
  norm_nonneg _

lemma lrWeight_le {N d : ℕ} {H : ℝ → SpinChainOp N d} (hH : Continuous H)
    (hsa : ∀ t, (H t).adjoint = H t) (A : SpinChainOp N d) (k : ℤ) (t : ℝ) :
    lrWeight H A k t ≤ 2 * ‖A‖ := by
  calc lrWeight H A k t
      ≤ 2 * ‖heisenbergEvol H t A‖ := norm_projSuperop_le _ _
    _ = 2 * ‖A‖ := by rw [norm_heisenbergEvol hH hsa t A]

lemma lrRevWeight_le {N d : ℕ} {H : ℝ → SpinChainOp N d} (hH : Continuous H)
    (hsa : ∀ t, (H t).adjoint = H t) (T : ℝ) (A : SpinChainOp N d) (k : ℤ) (s : ℝ) :
    lrRevWeight H T A k s ≤ 2 * ‖A‖ := by
  have hHrev : Continuous (fun u ↦ H (T - u)) := hH.comp (continuous_const.sub continuous_id)
  have hsarev : ∀ u, (H (T - u)).adjoint = H (T - u) := fun u ↦ hsa (T - u)
  calc lrRevWeight H T A k s
      ≤ 2 * ‖superProp (fun u ↦ H (T - u)) s 0 A‖ := norm_projSuperop_le _ _
    _ = 2 * ‖A‖ := by rw [norm_superProp hHrev hsarev s 0 A]

lemma lrWeight_le_two_mul_of_le {N d : ℕ} (H : ℝ → SpinChainOp N d) (A : SpinChainOp N d)
    {k₁ k₂ : ℤ} (hk : k₁ ≤ k₂) (t : ℝ) :
    lrWeight H A k₂ t ≤ 2 * lrWeight H A k₁ t := by
  rw [lrWeight, ← projSuperop_projSuperop_of_subset (geSites_mono hk)]
  exact norm_projSuperop_le _ _

lemma lrRevWeight_le_two_mul_of_le {N d : ℕ} (H : ℝ → SpinChainOp N d) (T : ℝ)
    (A : SpinChainOp N d) {k₁ k₂ : ℤ} (hk : k₁ ≤ k₂) (s : ℝ) :
    lrRevWeight H T A k₂ s ≤ 2 * lrRevWeight H T A k₁ s := by
  rw [lrRevWeight, ← projSuperop_projSuperop_of_subset (geSites_mono hk)]
  exact norm_projSuperop_le _ _

lemma continuous_lrWeight {N d : ℕ} {H : ℝ → SpinChainOp N d} (hH : Continuous H)
    (A : SpinChainOp N d) (k : ℤ) :
    Continuous (lrWeight H A k) :=
  (projCLM (geSites N k)).continuous.comp (continuous_heisenbergEvol hH A) |>.norm

lemma continuous_lrRevWeight {N d : ℕ} {H : ℝ → SpinChainOp N d} (hH : Continuous H)
    (T : ℝ) (A : SpinChainOp N d) (k : ℤ) :
    Continuous (lrRevWeight H T A k) := by
  have hHrev : Continuous (fun u ↦ H (T - u)) := hH.comp (continuous_const.sub continuous_id)
  exact (projCLM (geSites N k)).continuous.comp (continuous_superProp_left hHrev 0 A) |>.norm

lemma lrWeight_eq_lrRevWeight {N d : ℕ} {H : ℝ → SpinChainOp N d} (hH : Continuous H)
    (hsa : ∀ t, (H t).adjoint = H t) (T : ℝ) (A : SpinChainOp N d) (k : ℤ) :
    lrWeight H A k T = lrRevWeight H T A k T := by
  rw [lrWeight, lrRevWeight, heisenbergEvol_eq_superProp_rev hH hsa T A]

end SpreadWeights

section NearestNeighborModel

private lemma continuous_sum_op {N d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → SpinChainOp N d) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun t ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hf_s : Continuous (fun t ↦ ∑ i ∈ s, f i t) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hf_a : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    simpa only [Finset.sum_insert ha] using continuous_add_op hf_a hf_s

/-- A one-dimensional $N$-site $d$-state nearest-neighbor quantum spin chain with continuous
self-adjoint bond interactions $\lVert H_{j,j+1}(t) \rVert \le J$ and static on-site fields
$-\sum_{j=0}^{N-1} h_j \iota_j(\hat{s}_j)$. -/
structure NearestNeighborChain (N d : ℕ) where
  /-- Uniform operator-norm bound $J \ge 0$ on nearest-neighbor bond interactions. -/
  J : ℝ
  hJ : 0 ≤ J
  /-- Time-dependent nearest-neighbor bond Hamiltonian $H_{j,j+1}(t)$ supported on $\{j, j+1\}$. -/
  bond : Fin (N - 1) → ℝ → SpinChainOp N d
  hbond_cont : ∀ j, Continuous (bond j)
  hbond_sa : ∀ j t, (bond j t).adjoint = bond j t
  hbond_supp : ∀ j t, IsSupportedOn ({⟨j.val, by omega⟩, ⟨j.val + 1, by omega⟩} : Finset (Fin N))
    (bond j t)
  hbond_norm : ∀ j t, ‖bond j t‖ ≤ J
  /-- Static self-adjoint single-site operator $\hat{s}_j$ on site $j$. -/
  localOp : Fin N → LocalOp d
  hlocal_sa : ∀ j, (localOp j).adjoint = localOp j
  /-- Real static on-site field strength $h_j \in \mathbb{R}$ at site $j$. -/
  field : Fin N → ℝ

namespace NearestNeighborChain

/-- Total bond interaction Hamiltonian $\sum_{j=0}^{N-2} H_{j,j+1}(t)$. -/
@[expose] noncomputable def bondHamiltonian {N d : ℕ} (C : NearestNeighborChain N d) (t : ℝ) :
    SpinChainOp N d :=
  ∑ j : Fin (N - 1), C.bond j t

/-- Total static on-site field Hamiltonian $\sum_{j=0}^{N-1} h_j \iota_j(\hat{s}_j)$. -/
@[expose] noncomputable def fieldHamiltonian {N d : ℕ} (C : NearestNeighborChain N d) :
    SpinChainOp N d :=
  ∑ j : Fin N, (C.field j : ℂ) • embedSiteOp j (C.localOp j)

/-- Full time-dependent spin-chain Hamiltonian
$H(t) = \sum_{j=0}^{N-2} H_{j,j+1}(t) - \sum_{j=0}^{N-1} h_j \iota_j(\hat{s}_j)$. -/
@[expose] noncomputable def hamiltonian {N d : ℕ} (C : NearestNeighborChain N d) (t : ℝ) :
    SpinChainOp N d :=
  C.bondHamiltonian t - C.fieldHamiltonian

lemma bondHamiltonian_def {N d : ℕ} (C : NearestNeighborChain N d) (t : ℝ) :
    C.bondHamiltonian t = ∑ j : Fin (N - 1), C.bond j t :=
  rfl

lemma fieldHamiltonian_def {N d : ℕ} (C : NearestNeighborChain N d) :
    C.fieldHamiltonian = ∑ j : Fin N, (C.field j : ℂ) • embedSiteOp j (C.localOp j) :=
  rfl

lemma hamiltonian_def {N d : ℕ} (C : NearestNeighborChain N d) (t : ℝ) :
    C.hamiltonian t = C.bondHamiltonian t - C.fieldHamiltonian :=
  rfl

lemma continuous_bondHamiltonian {N d : ℕ} (C : NearestNeighborChain N d) :
    Continuous C.bondHamiltonian :=
  continuous_sum_op Finset.univ (fun j t ↦ C.bond j t) fun j _ ↦ C.hbond_cont j

lemma adjoint_bondHamiltonian {N d : ℕ} (C : NearestNeighborChain N d) (t : ℝ) :
    (C.bondHamiltonian t).adjoint = C.bondHamiltonian t := by
  simp only [bondHamiltonian, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ C.hbond_sa j t

lemma adjoint_fieldHamiltonian {N d : ℕ} (C : NearestNeighborChain N d) :
    C.fieldHamiltonian.adjoint = C.fieldHamiltonian := by
  simp only [fieldHamiltonian, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  apply ContinuousLinearMap.ext
  intro ψ
  apply ext_inner_right ℂ
  intro φ
  rw [ContinuousLinearMap.adjoint_inner_left, smul_apply, inner_smul_right,
    smul_apply, inner_smul_left, Complex.conj_ofReal]
  conv_rhs => rw [← C.hlocal_sa j, embedSiteOp_adjoint, ContinuousLinearMap.adjoint_inner_left]

lemma continuous_hamiltonian {N d : ℕ} (C : NearestNeighborChain N d) :
    Continuous C.hamiltonian :=
  C.continuous_bondHamiltonian.sub continuous_const

lemma adjoint_hamiltonian {N d : ℕ} (C : NearestNeighborChain N d) (t : ℝ) :
    (C.hamiltonian t).adjoint = C.hamiltonian t := by
  simp only [hamiltonian, map_sub, C.adjoint_bondHamiltonian t, C.adjoint_fieldHamiltonian]

/-- Single-site field-removal unitary $W_j(t) := \exp(i h_j t \, \iota_j(\hat{s}_j))$. -/
@[expose] noncomputable def siteFieldUnitary {N d : ℕ} (C : NearestNeighborChain N d) (j : Fin N)
    (t : ℝ) : SpinChainOp N d :=
  TauCeti.dysonSeriesLeft (fun _ ↦ (Complex.I * (C.field j : ℂ)) • embedSiteOp j (C.localOp j)) t

/-- Full field-removal product unitary
$W(t) := \prod_{j=0}^{N-1} \exp(i h_j t \, \iota_j(\hat{s}_j))$. -/
@[expose] noncomputable def fieldRemovalUnitary {N d : ℕ} (C : NearestNeighborChain N d) (t : ℝ) :
    SpinChainOp N d :=
  ((List.finRange N).map fun j ↦ C.siteFieldUnitary j t).prod

lemma siteFieldUnitary_def {N d : ℕ} (C : NearestNeighborChain N d) (j : Fin N) (t : ℝ) :
    C.siteFieldUnitary j t =
      TauCeti.dysonSeriesLeft
        (fun _ ↦ (Complex.I * (C.field j : ℂ)) • embedSiteOp j (C.localOp j)) t :=
  rfl

lemma fieldRemovalUnitary_def {N d : ℕ} (C : NearestNeighborChain N d) (t : ℝ) :
    C.fieldRemovalUnitary t = ((List.finRange N).map fun j ↦ C.siteFieldUnitary j t).prod :=
  rfl

lemma siteFieldUnitary_congr_site {N d : ℕ} {C₁ C₂ : NearestNeighborChain N d} (j : Fin N)
    (hlocal : C₁.localOp j = C₂.localOp j) (hfield : C₁.field j = C₂.field j) (t : ℝ) :
    C₁.siteFieldUnitary j t = C₂.siteFieldUnitary j t := by
  simp only [siteFieldUnitary_def, hlocal, hfield]

lemma fieldRemovalUnitary_congr {N d : ℕ} {C₁ C₂ : NearestNeighborChain N d}
    (hlocal : C₁.localOp = C₂.localOp) (hfield : C₁.field = C₂.field) (t : ℝ) :
    C₁.fieldRemovalUnitary t = C₂.fieldRemovalUnitary t := by
  simp only [fieldRemovalUnitary_def]
  congr 1
  exact List.map_congr_left fun j _ ↦
    siteFieldUnitary_congr_site j (congr_fun hlocal j) (congr_fun hfield j) t

lemma continuous_siteFieldUnitary {N d : ℕ} (C : NearestNeighborChain N d) (j : Fin N) :
    Continuous (C.siteFieldUnitary j) :=
  TauCeti.continuous_dysonSeriesLeft continuous_const

lemma isSupportedOn_siteFieldUnitary {N d : ℕ} (C : NearestNeighborChain N d) (j : Fin N)
    (t : ℝ) :
    IsSupportedOn ({j} : Finset (Fin N)) (C.siteFieldUnitary j t) := by
  refine isSupportedOn_dysonSeriesLeft continuous_const (fun _ ↦ ?_) t
  exact (isSupportedOn_embedSiteOp j (C.localOp j)).smul _

lemma siteFieldUnitary_adjoint_mul_self {N d : ℕ} (C : NearestNeighborChain N d) (j : Fin N)
    (t : ℝ) :
    (C.siteFieldUnitary j t).adjoint * C.siteFieldUnitary j t = 1 := by
  refine unitary_left_dysonSeriesLeft continuous_const (fun _ ↦ ?_) t
  apply ContinuousLinearMap.ext
  intro ψ
  apply ext_inner_right ℂ
  intro φ
  rw [ContinuousLinearMap.adjoint_inner_left, smul_apply, inner_smul_right,
    neg_apply, smul_apply, inner_neg_left, inner_smul_left]
  conv_rhs => rw [← C.hlocal_sa j, embedSiteOp_adjoint, ContinuousLinearMap.adjoint_inner_left]
  simp [Complex.conj_I, Complex.conj_ofReal]

lemma siteFieldUnitary_mul_adjoint_self {N d : ℕ} (C : NearestNeighborChain N d) (j : Fin N)
    (t : ℝ) :
    C.siteFieldUnitary j t * (C.siteFieldUnitary j t).adjoint = 1 := by
  refine unitary_right_dysonSeriesLeft continuous_const (fun _ ↦ ?_) t
  apply ContinuousLinearMap.ext
  intro ψ
  apply ext_inner_right ℂ
  intro φ
  rw [ContinuousLinearMap.adjoint_inner_left, smul_apply, inner_smul_right,
    neg_apply, smul_apply, inner_neg_left, inner_smul_left]
  conv_rhs => rw [← C.hlocal_sa j, embedSiteOp_adjoint, ContinuousLinearMap.adjoint_inner_left]
  simp [Complex.conj_I, Complex.conj_ofReal]

private lemma list_prod_unitary_adjoint_mul_self {N d : ℕ} (L : List (SpinChainOp N d))
    (h1 : ∀ U ∈ L, U.adjoint * U = 1) :
    L.prod.adjoint * L.prod = 1 := by
  induction L with
  | nil =>
    have hone : (1 : SpinChainOp N d).adjoint = 1 := ContinuousLinearMap.adjoint_id
    simp [hone]
  | cons U L ih =>
    rw [List.prod_cons, adjoint_mul_op]
    have hU := h1 U List.mem_cons_self
    have hL := ih fun V hV ↦ h1 V (List.mem_cons_of_mem U hV)
    calc L.prod.adjoint * U.adjoint * (U * L.prod)
        = L.prod.adjoint * (U.adjoint * U) * L.prod := by simp only [mul_assoc]
      _ = 1 := by rw [hU, mul_one, hL]

private lemma list_prod_unitary_mul_adjoint_self {N d : ℕ} (L : List (SpinChainOp N d))
    (h2 : ∀ U ∈ L, U * U.adjoint = 1) :
    L.prod * L.prod.adjoint = 1 := by
  induction L with
  | nil =>
    have hone : (1 : SpinChainOp N d).adjoint = 1 := ContinuousLinearMap.adjoint_id
    simp [hone]
  | cons U L ih =>
    rw [List.prod_cons, adjoint_mul_op]
    have hU := h2 U List.mem_cons_self
    have hL := ih fun V hV ↦ h2 V (List.mem_cons_of_mem U hV)
    calc U * L.prod * (L.prod.adjoint * U.adjoint)
        = U * (L.prod * L.prod.adjoint) * U.adjoint := by simp only [mul_assoc]
      _ = 1 := by rw [hL, mul_one, hU]

lemma continuous_fieldRemovalUnitary {N d : ℕ} (C : NearestNeighborChain N d) :
    Continuous C.fieldRemovalUnitary := by
  have hgen : ∀ l : List (Fin N),
      Continuous (fun t ↦ (l.map fun j ↦ C.siteFieldUnitary j t).prod) := by
    intro l
    induction l with
    | nil => simpa using continuous_const
    | cons j l ih =>
      simp only [List.map_cons, List.prod_cons]
      exact continuous_mul_op (C.continuous_siteFieldUnitary j) ih
  exact hgen (List.finRange N)

@[simp]
lemma fieldRemovalUnitary_zero {N d : ℕ} (C : NearestNeighborChain N d) :
    C.fieldRemovalUnitary 0 = 1 := by
  simp only [fieldRemovalUnitary]
  induction List.finRange N with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, ih, mul_one]
    exact TauCeti.dysonSeriesLeft_zero _

@[simp]
lemma fieldRemovalUnitary_adjoint_mul_self {N d : ℕ} (C : NearestNeighborChain N d) (t : ℝ) :
    (C.fieldRemovalUnitary t).adjoint * C.fieldRemovalUnitary t = 1 := by
  refine list_prod_unitary_adjoint_mul_self _ fun U hU ↦ ?_
  obtain ⟨j, _, rfl⟩ := List.mem_map.1 hU
  exact C.siteFieldUnitary_adjoint_mul_self j t

@[simp]
lemma fieldRemovalUnitary_mul_adjoint_self {N d : ℕ} (C : NearestNeighborChain N d) (t : ℝ) :
    C.fieldRemovalUnitary t * (C.fieldRemovalUnitary t).adjoint = 1 := by
  refine list_prod_unitary_mul_adjoint_self _ fun U hU ↦ ?_
  obtain ⟨j, _, rfl⟩ := List.mem_map.1 hU
  exact C.siteFieldUnitary_mul_adjoint_self j t

lemma hasDerivAt_fieldRemovalUnitary {N d : ℕ} (C : NearestNeighborChain N d) (t : ℝ) :
    HasDerivAt C.fieldRemovalUnitary
      ((Complex.I • C.fieldHamiltonian) * C.fieldRemovalUnitary t) t := by
  let gen : Fin N → SpinChainOp N d := fun j ↦
    (Complex.I * (C.field j : ℂ)) • embedSiteOp j (C.localOp j)
  have hgen_supp : ∀ j, IsSupportedOn ({j} : Finset (Fin N)) (gen j) :=
    fun j ↦ (isSupportedOn_embedSiteOp j (C.localOp j)).smul _
  have hlist : ∀ l : List (Fin N), l.Nodup →
      HasDerivAt (fun s ↦ (l.map fun j ↦ C.siteFieldUnitary j s).prod)
        ((l.map gen).sum * (l.map fun j ↦ C.siteFieldUnitary j t).prod) t := by
    intro l hnodup
    induction l with
    | nil =>
      simpa using hasDerivAt_const t (1 : SpinChainOp N d)
    | cons j l ih =>
      rw [List.nodup_cons] at hnodup
      have hU : HasDerivAt (C.siteFieldUnitary j) (gen j * C.siteFieldUnitary j t) t :=
        TauCeti.hasDerivAt_dysonSeriesLeft continuous_const t
      have hP := ih hnodup.2
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      have hcomm : C.siteFieldUnitary j t * (l.map gen).sum =
          (l.map gen).sum * C.siteFieldUnitary j t := by
        have hdisj : Disjoint ({j} : Finset (Fin N)) l.toFinset := by
          rw [Finset.disjoint_singleton_left, List.mem_toFinset]
          exact hnodup.1
        have hsum_supp : IsSupportedOn l.toFinset (l.map gen).sum := by
          rw [← List.sum_toFinset _ hnodup.2]
          exact IsSupportedOn.finset_sum l.toFinset gen fun k hk ↦
            (hgen_supp k).mono (Finset.singleton_subset_iff.2 hk)
        exact (C.isSupportedOn_siteFieldUnitary j t).commute_of_disjoint hdisj hsum_supp
      refine (hU.mul hP).congr_deriv ?_
      calc (gen j * C.siteFieldUnitary j t) * (l.map fun k ↦ C.siteFieldUnitary k t).prod +
            C.siteFieldUnitary j t * ((l.map gen).sum *
              (l.map fun k ↦ C.siteFieldUnitary k t).prod)
          = gen j * (C.siteFieldUnitary j t * (l.map fun k ↦ C.siteFieldUnitary k t).prod) +
              (C.siteFieldUnitary j t * (l.map gen).sum) *
                (l.map fun k ↦ C.siteFieldUnitary k t).prod := by simp only [mul_assoc]
        _ = (gen j + (l.map gen).sum) *
              (C.siteFieldUnitary j t * (l.map fun k ↦ C.siteFieldUnitary k t).prod) := by
            rw [hcomm, mul_assoc, ← add_mul]
  have hfull := hlist (List.finRange N) (List.nodup_finRange N)
  refine hfull.congr_deriv ?_
  congr 1
  rw [← List.sum_toFinset _ (List.nodup_finRange N)]
  have hfin : (List.finRange N).toFinset = Finset.univ := by
    ext j
    simp
  rw [hfin, fieldHamiltonian, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [gen, smul_smul]

lemma fieldRemovalUnitary_eq_dysonSeriesLeft {N d : ℕ} (C : NearestNeighborChain N d) (t : ℝ) :
    C.fieldRemovalUnitary t =
      TauCeti.dysonSeriesLeft (fun _ ↦ Complex.I • C.fieldHamiltonian) t := by
  have h := TauCeti.eq_dysonSeriesLeft_mul continuous_const C.hasDerivAt_fieldRemovalUnitary t
  simpa [C.fieldRemovalUnitary_zero] using h

lemma fieldHamiltonian_comm_fieldRemovalUnitary {N d : ℕ} (C : NearestNeighborChain N d)
    (t : ℝ) :
    C.fieldHamiltonian * C.fieldRemovalUnitary t =
      C.fieldRemovalUnitary t * C.fieldHamiltonian := by
  have hd1 : ∀ s, HasDerivAt (fun r ↦ C.fieldHamiltonian * C.fieldRemovalUnitary r)
      ((Complex.I • C.fieldHamiltonian) * (C.fieldHamiltonian * C.fieldRemovalUnitary s)) s := by
    intro s
    refine ((C.hasDerivAt_fieldRemovalUnitary s).const_mul C.fieldHamiltonian).congr_deriv ?_
    simp only [smul_mul_assoc, mul_smul_comm]
  have h1 := TauCeti.eq_dysonSeriesLeft_mul continuous_const hd1 t
  rw [C.fieldRemovalUnitary_zero, mul_one, ← C.fieldRemovalUnitary_eq_dysonSeriesLeft t] at h1
  exact h1

/-- Conjugating any operator supported on $S$ by a list of single-site unitaries preserves
support on $S$. -/
lemma isSupportedOn_list_site_unitary_conj {N d : ℕ} (S : Finset (Fin N))
    (U : Fin N → SpinChainOp N d) (hUsupp : ∀ j, IsSupportedOn ({j} : Finset (Fin N)) (U j))
    (hU2 : ∀ j, U j * (U j).adjoint = 1) (L : List (Fin N))
    {M : SpinChainOp N d} (hM : IsSupportedOn S M) :
    IsSupportedOn S ((L.map U).prod * M * (L.map U).prod.adjoint) := by
  induction L with
  | nil =>
    have hone : (1 : SpinChainOp N d).adjoint = 1 := ContinuousLinearMap.adjoint_id
    simpa [hone] using hM
  | cons j L ih =>
    rw [List.map_cons, List.prod_cons, adjoint_mul_op]
    set inner := (L.map U).prod * M * (L.map U).prod.adjoint
    have heq : U j * (L.map U).prod * M * ((L.map U).prod.adjoint * (U j).adjoint) =
        U j * inner * (U j).adjoint := by
      simp only [inner, mul_assoc]
    rw [heq]
    by_cases hj : j ∈ S
    · have hjS : IsSupportedOn S (U j) := (hUsupp j).mono (Finset.singleton_subset_iff.2 hj)
      exact (hjS.mul ih).mul hjS.adjoint
    · have hdisj : Disjoint ({j} : Finset (Fin N)) S := Finset.disjoint_singleton_left.2 hj
      have hcomm : U j * inner = inner * U j := (hUsupp j).commute_of_disjoint hdisj ih
      rw [hcomm, mul_assoc, hU2 j, mul_one]
      exact ih

/-- Conjugation of an $S$-supported operator by a product of single-site unitaries depends only
on the sites in $S$. -/
lemma list_site_unitary_conj_eq_filter {N d : ℕ} (S : Finset (Fin N))
    (U : Fin N → SpinChainOp N d) (hUsupp : ∀ j, IsSupportedOn ({j} : Finset (Fin N)) (U j))
    (hU2 : ∀ j, U j * (U j).adjoint = 1) (L : List (Fin N))
    {M : SpinChainOp N d} (hM : IsSupportedOn S M) :
    (L.map U).prod * M * (L.map U).prod.adjoint =
      ((L.filter (· ∈ S)).map U).prod * M * ((L.filter (· ∈ S)).map U).prod.adjoint := by
  induction L with
  | nil => simp
  | cons j L ih =>
    simp only [List.map_cons, List.prod_cons, adjoint_mul_op, List.filter_cons]
    have hinner_supp : IsSupportedOn S ((L.map U).prod * M * (L.map U).prod.adjoint) :=
      isSupportedOn_list_site_unitary_conj S U hUsupp hU2 L hM
    by_cases hj : j ∈ S
    · simp only [hj, decide_true, ↓reduceIte, List.map_cons, List.prod_cons, adjoint_mul_op]
      calc U j * (L.map U).prod * M * ((L.map U).prod.adjoint * (U j).adjoint)
          = U j * ((L.map U).prod * M * (L.map U).prod.adjoint) * (U j).adjoint := by
            simp only [mul_assoc]
        _ = U j * (((L.filter (· ∈ S)).map U).prod * M *
              ((L.filter (· ∈ S)).map U).prod.adjoint) * (U j).adjoint := by rw [ih]
        _ = U j * ((L.filter (· ∈ S)).map U).prod * M *
              (((L.filter (· ∈ S)).map U).prod.adjoint * (U j).adjoint) := by
            simp only [mul_assoc]
    · simp only [hj, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hdisj : Disjoint ({j} : Finset (Fin N)) S := Finset.disjoint_singleton_left.2 hj
      have hcomm : U j * ((L.map U).prod * M * (L.map U).prod.adjoint) =
          ((L.map U).prod * M * (L.map U).prod.adjoint) * U j :=
        (hUsupp j).commute_of_disjoint hdisj hinner_supp
      calc U j * (L.map U).prod * M * ((L.map U).prod.adjoint * (U j).adjoint)
          = (U j * ((L.map U).prod * M * (L.map U).prod.adjoint)) * (U j).adjoint := by
            simp only [mul_assoc]
        _ = (((L.map U).prod * M * (L.map U).prod.adjoint) * U j) * (U j).adjoint := by rw [hcomm]
        _ = ((L.map U).prod * M * (L.map U).prod.adjoint) * (U j * (U j).adjoint) := by
            simp only [mul_assoc]
        _ = (L.map U).prod * M * (L.map U).prod.adjoint := by rw [hU2 j, mul_one]
        _ = ((L.filter (· ∈ S)).map U).prod * M *
              ((L.filter (· ∈ S)).map U).prod.adjoint := ih

/-- Field-removed bond interaction $\overline{H}_{j,j+1}(s) := W(s) H_{j,j+1}(s) W(s)^\dagger$. -/
@[expose] noncomputable def transformedBond {N d : ℕ} (C : NearestNeighborChain N d)
    (j : Fin (N - 1)) (s t : ℝ) : SpinChainOp N d :=
  C.fieldRemovalUnitary s * C.bond j t * (C.fieldRemovalUnitary s).adjoint

/-- Field-removed horizon-$T$ reversed Hamiltonian
$\overline{H}^{(T)}(s) := \sum_{j=0}^{N-2} W(s) H_{j,j+1}(T - s) W(s)^\dagger$. -/
@[expose] noncomputable def transformedRevHamiltonian {N d : ℕ} (C : NearestNeighborChain N d)
    (T s : ℝ) : SpinChainOp N d :=
  ∑ j : Fin (N - 1), C.transformedBond j s (T - s)

lemma transformedBond_def {N d : ℕ} (C : NearestNeighborChain N d) (j : Fin (N - 1))
    (s t : ℝ) :
    C.transformedBond j s t =
      C.fieldRemovalUnitary s * C.bond j t * (C.fieldRemovalUnitary s).adjoint :=
  rfl

lemma transformedRevHamiltonian_def {N d : ℕ} (C : NearestNeighborChain N d)
    (T s : ℝ) :
    C.transformedRevHamiltonian T s = ∑ j : Fin (N - 1), C.transformedBond j s (T - s) :=
  rfl

lemma transformedBond_congr {N d : ℕ} {C₁ C₂ : NearestNeighborChain N d}
    (hlocal : C₁.localOp = C₂.localOp) (hfield : C₁.field = C₂.field)
    {j : Fin (N - 1)} {s t₁ t₂ : ℝ} (hb : C₁.bond j t₁ = C₂.bond j t₂) :
    C₁.transformedBond j s t₁ = C₂.transformedBond j s t₂ := by
  simp only [transformedBond_def, fieldRemovalUnitary_congr hlocal hfield s, hb]

lemma hamiltonian_congr {N d : ℕ} {C₁ C₂ : NearestNeighborChain N d}
    (hlocal : C₁.localOp = C₂.localOp) (hfield : C₁.field = C₂.field)
    {t₁ t₂ : ℝ} (hb : ∀ j, C₁.bond j t₁ = C₂.bond j t₂) :
    C₁.hamiltonian t₁ = C₂.hamiltonian t₂ := by
  simp only [hamiltonian_def, bondHamiltonian_def, fieldHamiltonian_def, hlocal, hfield]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ hb j

lemma isSupportedOn_transformedBond {N d : ℕ} (C : NearestNeighborChain N d) (j : Fin (N - 1))
    (s t : ℝ) :
    IsSupportedOn ({⟨j.val, by omega⟩, ⟨j.val + 1, by omega⟩} : Finset (Fin N))
      (C.transformedBond j s t) :=
  isSupportedOn_list_site_unitary_conj _ (fun k ↦ C.siteFieldUnitary k s)
    (fun k ↦ C.isSupportedOn_siteFieldUnitary k s)
    (fun k ↦ C.siteFieldUnitary_mul_adjoint_self k s)
    (List.finRange N) (C.hbond_supp j t)

lemma norm_transformedBond_le {N d : ℕ} (C : NearestNeighborChain N d) (j : Fin (N - 1))
    (s t : ℝ) :
    ‖C.transformedBond j s t‖ ≤ C.J := by
  rw [transformedBond, opNorm_unitary_conj (C.fieldRemovalUnitary_adjoint_mul_self s)
    (C.fieldRemovalUnitary_mul_adjoint_self s)]
  exact C.hbond_norm j t

lemma continuous_transformedBond_diag {N d : ℕ} (C : NearestNeighborChain N d)
    (j : Fin (N - 1)) (T : ℝ) :
    Continuous (fun s ↦ C.transformedBond j s (T - s)) := by
  have hW := C.continuous_fieldRemovalUnitary
  have hWa := continuous_adjoint_op hW
  have hb : Continuous (fun s ↦ C.bond j (T - s)) :=
    (C.hbond_cont j).comp (continuous_const.sub continuous_id)
  exact continuous_mul_op (continuous_mul_op hW hb) hWa

lemma adjoint_transformedBond {N d : ℕ} (C : NearestNeighborChain N d) (j : Fin (N - 1))
    (s t : ℝ) :
    (C.transformedBond j s t).adjoint = C.transformedBond j s t := by
  rw [transformedBond, adjoint_mul_op, adjoint_mul_op,
    ContinuousLinearMap.adjoint_adjoint, C.hbond_sa j t]
  simp only [mul_assoc]

lemma continuous_transformedRevHamiltonian {N d : ℕ} (C : NearestNeighborChain N d) (T : ℝ) :
    Continuous (C.transformedRevHamiltonian T) :=
  continuous_sum_op Finset.univ (fun j s ↦ C.transformedBond j s (T - s))
    fun j _ ↦ C.continuous_transformedBond_diag j T

lemma adjoint_transformedRevHamiltonian {N d : ℕ} (C : NearestNeighborChain N d) (T s : ℝ) :
    (C.transformedRevHamiltonian T s).adjoint = C.transformedRevHamiltonian T s := by
  simp only [transformedRevHamiltonian, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ C.adjoint_transformedBond j s (T - s)

lemma transformedRevHamiltonian_eq_conj {N d : ℕ} (C : NearestNeighborChain N d) (T s : ℝ) :
    C.transformedRevHamiltonian T s =
      C.fieldRemovalUnitary s * C.bondHamiltonian (T - s) * (C.fieldRemovalUnitary s).adjoint := by
  simp only [transformedRevHamiltonian, transformedBond, bondHamiltonian, Finset.mul_sum,
    Finset.sum_mul]

lemma backwardSchrodingerProp_transformedRev {N d : ℕ} (C : NearestNeighborChain N d)
    (T s : ℝ) :
    backwardSchrodingerProp (C.transformedRevHamiltonian T) s =
      C.fieldRemovalUnitary s * backwardSchrodingerProp (fun u ↦ C.hamiltonian (T - u)) s := by
  let Hrev : ℝ → SpinChainOp N d := fun u ↦ C.hamiltonian (T - u)
  have hHrev : Continuous Hrev := C.continuous_hamiltonian.comp (continuous_const.sub continuous_id)
  have hd : ∀ r, HasDerivAt (fun u ↦ C.fieldRemovalUnitary u * backwardSchrodingerProp Hrev u)
      ((Complex.I • C.transformedRevHamiltonian T r) *
        (C.fieldRemovalUnitary r * backwardSchrodingerProp Hrev r)) r := by
    intro r
    have hW := C.hasDerivAt_fieldRemovalUnitary r
    have hV := hasDerivAt_backwardSchrodingerProp hHrev r
    refine (hW.mul hV).congr_deriv ?_
    have hW1 : (C.fieldRemovalUnitary r).adjoint * C.fieldRemovalUnitary r = 1 :=
      C.fieldRemovalUnitary_adjoint_mul_self r
    have hcomm := C.fieldHamiltonian_comm_fieldRemovalUnitary r
    change (Complex.I • C.fieldHamiltonian * C.fieldRemovalUnitary r) *
        backwardSchrodingerProp Hrev r +
      C.fieldRemovalUnitary r *
        (Complex.I • (C.bondHamiltonian (T - r) - C.fieldHamiltonian) *
          backwardSchrodingerProp Hrev r) =
      (Complex.I • C.transformedRevHamiltonian T r) *
        (C.fieldRemovalUnitary r * backwardSchrodingerProp Hrev r)
    calc (Complex.I • C.fieldHamiltonian * C.fieldRemovalUnitary r) *
            backwardSchrodingerProp Hrev r +
          C.fieldRemovalUnitary r *
            (Complex.I • (C.bondHamiltonian (T - r) - C.fieldHamiltonian) *
              backwardSchrodingerProp Hrev r)
        = (Complex.I • (C.fieldHamiltonian * C.fieldRemovalUnitary r -
            C.fieldRemovalUnitary r * C.fieldHamiltonian) +
            Complex.I • (C.fieldRemovalUnitary r * C.bondHamiltonian (T - r))) *
            backwardSchrodingerProp Hrev r := by
          simp only [sub_eq_add_neg, add_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm,
            neg_mul, mul_neg, smul_neg, mul_assoc]
          abel
      _ = (Complex.I • (C.fieldRemovalUnitary r * C.bondHamiltonian (T - r) *
            ((C.fieldRemovalUnitary r).adjoint * C.fieldRemovalUnitary r))) *
            backwardSchrodingerProp Hrev r := by
          rw [hcomm, sub_self, smul_zero, zero_add, hW1, mul_one]
      _ = (Complex.I • C.transformedRevHamiltonian T r) *
            (C.fieldRemovalUnitary r * backwardSchrodingerProp Hrev r) := by
          rw [C.transformedRevHamiltonian_eq_conj T r]
          simp only [smul_mul_assoc, mul_assoc]
  have hsol := TauCeti.eq_dysonSeriesLeft_mul
    (continuous_const_smul_op Complex.I (C.continuous_transformedRevHamiltonian T)) hd s
  rw [← backwardSchrodingerProp_def, C.fieldRemovalUnitary_zero, backwardSchrodingerProp_zero,
    mul_one, mul_one] at hsol
  exact hsol.symm

/-- Field-removal invariance of the spread weight:
$f_{x,T}(k, s) = \lVert \mathcal{P}_{\ge k}(\mathcal{U}_{\overline{H}^{(T)}}(s, 0)(A)) \rVert$. -/
theorem lrRevWeight_eq_transformed {N d : ℕ} (C : NearestNeighborChain N d) (T : ℝ)
    (A : SpinChainOp N d) (k : ℤ) (s : ℝ) :
    lrRevWeight C.hamiltonian T A k s =
      ‖projSuperop (geSites N k) (superProp (C.transformedRevHamiltonian T) s 0 A)‖ := by
  have hone : (1 : SpinChainOp N d).adjoint = 1 := ContinuousLinearMap.adjoint_id
  have hV := C.backwardSchrodingerProp_transformedRev T s
  have hsuper : superProp (C.transformedRevHamiltonian T) s 0 A =
      C.fieldRemovalUnitary s * superProp (fun u ↦ C.hamiltonian (T - u)) s 0 A *
        (C.fieldRemovalUnitary s).adjoint := by
    rw [superProp_def, superProp_def]
    simp_rw [backwardSchrodingerProp_zero]
    simp only [hone, mul_one, hV, adjoint_mul_op, mul_assoc]
  rw [hsuper, lrRevWeight]
  symm
  refine norm_projSuperop_prod_unitary_conj (geSites N k)
    ((List.finRange N).map fun j ↦ C.siteFieldUnitary j s) ?_ _
  intro U hU
  obtain ⟨j, _, rfl⟩ := List.mem_map.1 hU
  by_cases hj : j ∈ geSites N k
  · exact ⟨{j}, Or.inl (Finset.singleton_subset_iff.2 hj),
      C.isSupportedOn_siteFieldUnitary j s, C.siteFieldUnitary_adjoint_mul_self j s,
      C.siteFieldUnitary_mul_adjoint_self j s⟩
  · exact ⟨{j}, Or.inr (Finset.disjoint_singleton_left.2 hj),
      C.isSupportedOn_siteFieldUnitary j s, C.siteFieldUnitary_adjoint_mul_self j s,
      C.siteFieldUnitary_mul_adjoint_self j s⟩

/-- Local integral step on the horizon-$T$ reversed chain: for any $k \le j$ with $x \le j < N - 1$,
$T \in \mathbb{R}$, and $s \ge 0$,
$f_{x,T}(j + 1, s) \le 4J \int_0^s f_{x,T}(k, u)\,\mathrm{d}u$. -/
theorem lrRevWeight_succ_le_integral {N d : ℕ} (C : NearestNeighborChain N d) (T : ℝ)
    {x j : Fin N} {A_x : SpinChainOp N d} (hAx : IsSupportedOn ({x} : Finset (Fin N)) A_x)
    {k : ℤ} (hkj : k ≤ (j : ℤ)) (hxj : x ≤ j) (hjN : j.val + 1 < N) {s : ℝ} (hs : 0 ≤ s) :
    lrRevWeight C.hamiltonian T A_x ((j : ℤ) + 1) s ≤
      4 * C.J * ∫ u in 0..s, lrRevWeight C.hamiltonian T A_x k u := by
  let jBond : Fin (N - 1) := ⟨j.val, by omega⟩
  let W : ℝ → SpinChainOp N d := fun u ↦ C.transformedBond jBond u (T - u)
  let H₁ : ℝ → SpinChainOp N d := fun u ↦
    ∑ m ∈ Finset.univ.filter (fun m : Fin (N - 1) ↦ m.val < j.val),
      C.transformedBond m u (T - u)
  let H₂ : ℝ → SpinChainOp N d := fun u ↦
    ∑ m ∈ Finset.univ.filter (fun m : Fin (N - 1) ↦ j.val < m.val),
      C.transformedBond m u (T - u)
  let H₀ : ℝ → SpinChainOp N d := fun u ↦ H₁ u + H₂ u
  have hHrev : ∀ u, C.transformedRevHamiltonian T u = H₀ u + W u := by
    intro u
    rw [transformedRevHamiltonian]
    have hpart1 : Finset.univ =
        insert jBond (Finset.univ.erase jBond) := (Finset.insert_erase (Finset.mem_univ jBond)).symm
    have hpart2 : Finset.univ.erase jBond =
        (Finset.univ.filter (fun m : Fin (N - 1) ↦ m.val < j.val)) ∪
        (Finset.univ.filter (fun m : Fin (N - 1) ↦ j.val < m.val)) := by
      ext m
      simp only [Finset.mem_erase, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
        and_true, Fin.ne_iff_vne]
      change m.val ≠ j.val ↔ m.val < j.val ∨ j.val < m.val
      rcases lt_trichotomy m.val j.val with h | h | h
      · simp [h, Nat.ne_of_lt]
      · simp [h]
      · simp [h, Nat.ne_of_gt]
    have hdisj_idx : Disjoint
        (Finset.univ.filter (fun m : Fin (N - 1) ↦ m.val < j.val))
        (Finset.univ.filter (fun m : Fin (N - 1) ↦ j.val < m.val)) := by
      rw [Finset.disjoint_left]
      intro m hm₁ hm₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm₁ hm₂
      omega
    rw [hpart1, Finset.sum_insert (Finset.notMem_erase jBond _), hpart2,
      Finset.sum_union hdisj_idx]
    simp only [H₀, H₁, H₂, W]
    abel
  have hW_cont : Continuous W := C.continuous_transformedBond_diag jBond T
  have hW_sa : ∀ u, (W u).adjoint = W u := fun u ↦ C.adjoint_transformedBond jBond u (T - u)
  have hW_supp : ∀ u, IsSupportedOn (geSites N k) (W u) := by
    intro u
    refine (C.isSupportedOn_transformedBond jBond u (T - u)).mono ?_
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [mem_geSites]
    rcases hi with rfl | rfl <;> simp only [jBond] <;> omega
  have hW_norm : ∀ u, ‖W u‖ ≤ C.J := fun u ↦ C.norm_transformedBond_le jBond u (T - u)
  have hH₁_cont : Continuous H₁ :=
    continuous_sum_op _ (fun m u ↦ C.transformedBond m u (T - u))
      fun m _ ↦ C.continuous_transformedBond_diag m T
  have hH₁_sa : ∀ u, (H₁ u).adjoint = H₁ u := fun u ↦ by
    simp only [H₁, map_sum]
    exact Finset.sum_congr rfl fun m _ ↦ C.adjoint_transformedBond m u (T - u)
  have hH₁_supp : ∀ u, IsSupportedOn (Finset.univ \ geSites N ((j : ℤ) + 1)) (H₁ u) := by
    intro u
    rw [sdiff_geSites_succ]
    refine IsSupportedOn.finset_sum _ _ fun m hm ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    have hmN : m.val < N - 1 := m.isLt
    refine (C.isSupportedOn_transformedBond m u (T - u)).mono ?_
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [mem_leSites]
    rcases hi with rfl | rfl <;> dsimp only <;> omega
  have hH₂_cont : Continuous H₂ :=
    continuous_sum_op _ (fun m u ↦ C.transformedBond m u (T - u))
      fun m _ ↦ C.continuous_transformedBond_diag m T
  have hH₂_sa : ∀ u, (H₂ u).adjoint = H₂ u := fun u ↦ by
    simp only [H₂, map_sum]
    exact Finset.sum_congr rfl fun m _ ↦ C.adjoint_transformedBond m u (T - u)
  have hH₂_supp : ∀ u, IsSupportedOn (geSites N ((j : ℤ) + 1)) (H₂ u) := by
    intro u
    refine IsSupportedOn.finset_sum _ _ fun m hm ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    have hmN : m.val < N - 1 := m.isLt
    refine (C.isSupportedOn_transformedBond m u (T - u)).mono ?_
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [mem_geSites]
    rcases hi with rfl | rfl <;> dsimp only <;> omega
  have hH₀_cont : Continuous H₀ := continuous_add_op hH₁_cont hH₂_cont
  have hH₀_sa : ∀ u, (H₀ u).adjoint = H₀ u := fun u ↦ by
    simp only [H₀, map_add, hH₁_sa u, hH₂_sa u]
  have hduhamel := superProp_duhamel hH₀_cont hH₀_sa hW_cont hW_sa s 0 A_x
  have hHrev_fn : C.transformedRevHamiltonian T = fun u ↦ H₀ u + W u := funext hHrev
  rw [lrRevWeight_eq_transformed C T A_x ((j : ℤ) + 1) s, hHrev_fn, hduhamel, projSuperop_add]
  have hzero : projSuperop (geSites N ((j : ℤ) + 1)) (superProp H₀ s 0 A_x) = 0 := by
    rw [projSuperop_superProp_comm_of_decoupled (geSites N ((j : ℤ) + 1)) (fun _ ↦ rfl)
      hH₁_cont hH₁_sa hH₁_supp hH₂_cont hH₂_sa hH₂_supp s 0 A_x]
    have hAx0 : projSuperop (geSites N ((j : ℤ) + 1)) A_x = 0 :=
      projSuperop_eq_zero_of_disjoint
        (disjoint_singleton_geSites (by exact_mod_cast Nat.lt_succ_of_le hxj)) hAx
    have hone : (1 : SpinChainOp N d).adjoint = 1 := ContinuousLinearMap.adjoint_id
    rw [superProp_def, backwardSchrodingerProp_zero, hone, hAx0]
    simp
  rw [hzero, zero_add]
  set F : ℝ → SpinChainOp N d := fun u ↦
    superProp H₀ s u (liouvillian W u (superProp (C.transformedRevHamiltonian T) u 0 A_x))
  have hF_cont : Continuous F := by
    have hV₀ := continuous_backwardSchrodingerProp hH₀_cont
    have hV₀a := continuous_adjoint_op hV₀
    have hX := continuous_superProp_left (C.continuous_transformedRevHamiltonian T) 0 A_x
    have hLX : Continuous (fun u ↦
        liouvillian W u (superProp (C.transformedRevHamiltonian T) u 0 A_x)) := by
      change Continuous (fun u ↦
        Complex.I • (W u * superProp (C.transformedRevHamiltonian T) u 0 A_x -
          superProp (C.transformedRevHamiltonian T) u 0 A_x * W u))
      exact continuous_const_smul_op Complex.I
        (continuous_sub_op (continuous_mul_op hW_cont hX) (continuous_mul_op hX hW_cont))
    have hFeq : F = fun u ↦
        backwardSchrodingerProp H₀ s * (backwardSchrodingerProp H₀ u).adjoint *
          liouvillian W u (superProp (C.transformedRevHamiltonian T) u 0 A_x) *
          backwardSchrodingerProp H₀ u * (backwardSchrodingerProp H₀ s).adjoint := by
      funext u
      exact superProp_def H₀ s u _
    rw [hFeq]
    exact continuous_mul_op
      (continuous_mul_op
        (continuous_mul_op (continuous_mul_op continuous_const hV₀a) hLX)
        hV₀)
      continuous_const
  have hint : IntervalIntegrable F volume 0 s := hF_cont.intervalIntegrable 0 s
  have hcomm_int : projSuperop (geSites N ((j : ℤ) + 1)) (∫ u in 0..s, F u) =
      ∫ u in 0..s, projSuperop (geSites N ((j : ℤ) + 1)) (F u) :=
    ((projCLM (geSites N ((j : ℤ) + 1))).intervalIntegral_comp_comm hint).symm
  have hF_eq : (fun u ↦ superProp H₀ s u
      (liouvillian W u (superProp (fun r ↦ H₀ r + W r) u 0 A_x))) = F := by
    simp only [F, hHrev_fn]
  rw [hF_eq, hcomm_int]
  have hbound : ∀ u ∈ Set.Icc 0 s,
      ‖projSuperop (geSites N ((j : ℤ) + 1)) (F u)‖ ≤
        4 * C.J * lrRevWeight C.hamiltonian T A_x k u := by
    intro u _
    have hL : liouvillian W u (superProp (C.transformedRevHamiltonian T) u 0 A_x) =
        liouvillian W u
          (projSuperop (geSites N k) (superProp (C.transformedRevHamiltonian T) u 0 A_x)) :=
      (liouvillian_projSuperop_of_subset Finset.Subset.rfl (hW_supp u) _).symm
    calc ‖projSuperop (geSites N ((j : ℤ) + 1)) (F u)‖
        ≤ 2 * ‖F u‖ := norm_projSuperop_le _ _
      _ = 2 * ‖liouvillian W u (superProp (C.transformedRevHamiltonian T) u 0 A_x)‖ := by
          rw [norm_superProp hH₀_cont hH₀_sa s u]
      _ = 2 * ‖liouvillian W u
            (projSuperop (geSites N k) (superProp (C.transformedRevHamiltonian T) u 0 A_x))‖ := by
          rw [hL]
      _ ≤ 2 * (2 * ‖W u‖ *
            ‖projSuperop (geSites N k) (superProp (C.transformedRevHamiltonian T) u 0 A_x)‖) := by
          gcongr
          exact norm_liouvillian_apply_le W u _
      _ ≤ 2 * (2 * C.J * lrRevWeight C.hamiltonian T A_x k u) := by
          rw [← lrRevWeight_eq_transformed C T A_x k u]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hW_norm u) zero_le_two)
              (norm_nonneg _))
            zero_le_two
      _ = 4 * C.J * lrRevWeight C.hamiltonian T A_x k u := by ring
  have hint_norm : IntervalIntegrable
      (fun u ↦ 4 * C.J * lrRevWeight C.hamiltonian T A_x k u) volume 0 s :=
    (continuous_const.mul
      (continuous_lrRevWeight C.continuous_hamiltonian T A_x k)).intervalIntegrable 0 s
  have hint_proj : IntervalIntegrable
      (fun u ↦ projSuperop (geSites N ((j : ℤ) + 1)) (F u)) volume 0 s :=
    ((projCLM (geSites N ((j : ℤ) + 1))).continuous.comp hF_cont).intervalIntegrable 0 s
  calc ‖∫ u in 0..s, projSuperop (geSites N ((j : ℤ) + 1)) (F u)‖
      ≤ ∫ u in 0..s, ‖projSuperop (geSites N ((j : ℤ) + 1)) (F u)‖ :=
        norm_integral_le_integral_norm hs
    _ ≤ ∫ u in 0..s, 4 * C.J * lrRevWeight C.hamiltonian T A_x k u :=
        integral_mono_on hs hint_proj.norm hint_norm hbound
    _ = 4 * C.J * ∫ u in 0..s, lrRevWeight C.hamiltonian T A_x k u := by
        simpa only [smul_eq_mul] using intervalIntegral.integral_const_mul (4 * C.J)
          (fun u ↦ lrRevWeight C.hamiltonian T A_x k u)

/-- When the bond interactions are time-independent, the forward Lieb–Robinson weight satisfies
$f_x(j + 1, t) \le 4J \int_0^t f_x(k, u)\,\mathrm{d}u$. -/
theorem lrWeight_succ_le_integral_of_const {N d : ℕ} (C : NearestNeighborChain N d)
    (hconst : ∀ j t, C.bond j t = C.bond j 0) {x j : Fin N} {A_x : SpinChainOp N d}
    (hAx : IsSupportedOn ({x} : Finset (Fin N)) A_x) {k : ℤ} (hkj : k ≤ (j : ℤ))
    (hxj : x ≤ j) (hjN : j.val + 1 < N) {t : ℝ} (ht : 0 ≤ t) :
    lrWeight C.hamiltonian A_x ((j : ℤ) + 1) t ≤
      4 * C.J * ∫ u in 0..t, lrWeight C.hamiltonian A_x k u := by
  have hHeq : ∀ T u, C.hamiltonian (T - u) = C.hamiltonian u := by
    intro T u
    simp only [hamiltonian, bondHamiltonian, hconst _ (T - u), hconst _ u]
  have hwt : ∀ T m u, lrRevWeight C.hamiltonian T A_x m u = lrWeight C.hamiltonian A_x m u := by
    intro T m u
    have hfun : (fun r ↦ C.hamiltonian (T - r)) = fun r ↦ C.hamiltonian (u - r) := by
      funext r
      rw [hHeq T r, hHeq u r]
    rw [lrRevWeight, hfun, ← lrRevWeight,
      ← lrWeight_eq_lrRevWeight C.continuous_hamiltonian C.adjoint_hamiltonian u A_x m]
  rw [← hwt t ((j : ℤ) + 1) t]
  have h1 := lrRevWeight_succ_le_integral C t hAx hkj hxj hjN ht
  refine h1.trans_eq ?_
  congr 1
  refine integral_congr fun u _ ↦ hwt t k u

end NearestNeighborChain

end NearestNeighborModel

section NestedBoundsAndMainTheorem

/-- Nested integral induction: if continuous functions $g_0, \dots, g_m : \mathbb{R} \to \mathbb{R}$
satisfy $g_0(s) \le M$ and $g_{r+1}(s) \le c \int_0^s g_r(u)\,\mathrm{d}u$ for all $s \in [0, t]$
($t \ge 0$, $c \ge 0$), then $g_m(t) \le M \frac{(c t)^m}{m!}$. -/
theorem nested_integral_factorial_bound {m : ℕ} (g : ℕ → ℝ → ℝ) {M c t : ℝ}
    (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hcont : ∀ r ≤ m, Continuous (g r))
    (h0 : ∀ s ∈ Set.Icc 0 t, g 0 s ≤ M)
    (hstep : ∀ r < m, ∀ s ∈ Set.Icc 0 t, g (r + 1) s ≤ c * ∫ u in 0..s, g r u) :
    g m t ≤ M * (c * t) ^ m / Nat.factorial m := by
  suffices ∀ r ≤ m, ∀ s ∈ Set.Icc 0 t, g r s ≤ M * (c * s) ^ r / Nat.factorial r from
    this m le_rfl t ⟨ht, le_rfl⟩
  intro r
  induction r with
  | zero =>
    intro _ s hs
    simpa using h0 s hs
  | succ r ih =>
    intro hr s hs
    have hrm : r < m := hr
    have hrm_le : r ≤ m := Nat.le_of_succ_le hr
    have ih' : ∀ u ∈ Set.Icc 0 t, g r u ≤ M * (c * u) ^ r / Nat.factorial r := ih hrm_le
    have hsub : Set.Icc 0 s ⊆ Set.Icc 0 t := Set.Icc_subset_Icc_right hs.2
    have hbound : ∀ u ∈ Set.Icc 0 s, g r u ≤ (M * c ^ r / Nat.factorial r) * u ^ r := by
      intro u hu
      have hu_icc : u ∈ Set.Icc 0 t := hsub hu
      calc g r u ≤ M * (c * u) ^ r / Nat.factorial r := ih' u hu_icc
        _ = (M * c ^ r / Nat.factorial r) * u ^ r := by ring
    have hint1 : IntervalIntegrable (g r) volume 0 s :=
      (hcont r hrm_le).intervalIntegrable 0 s
    have hint2 :
        IntervalIntegrable (fun u : ℝ ↦ (M * c ^ r / Nat.factorial r) * u ^ r) volume 0 s :=
      (continuous_const.mul (continuous_pow r)).intervalIntegrable 0 s
    have hint_mono : ∫ u in 0..s, g r u ≤ ∫ u in 0..s, (M * c ^ r / Nat.factorial r) * u ^ r :=
      integral_mono_on hs.1 hint1 hint2 hbound
    have hint_eval : (∫ u in 0..s, (M * c ^ r / Nat.factorial r) * u ^ r) =
        (M * c ^ r / Nat.factorial r) * (s ^ (r + 1) / (r + 1)) := by
      rw [intervalIntegral.integral_const_mul, integral_pow]
      simp
    calc g (r + 1) s
        ≤ c * ∫ u in 0..s, g r u := hstep r hrm s hs
      _ ≤ c * ((M * c ^ r / Nat.factorial r) * (s ^ (r + 1) / (r + 1))) := by
          gcongr
          exact hint_mono.trans_eq hint_eval
      _ = M * (c * s) ^ (r + 1) / Nat.factorial (r + 1) := by
          rw [Nat.factorial_succ]
          push_cast
          simp only [div_eq_mul_inv, mul_inv]
          ring

/-- Elementary factorial-exponential upper bound: for all $u \ge 0$ and $m \in \mathbb{N}$,
$\frac{u^m}{m!} \le \exp(e u - m)$. -/
theorem pow_div_factorial_le_exp_mul_sub {u : ℝ} (hu : 0 ≤ u) (m : ℕ) :
    u ^ m / Nat.factorial m ≤ Real.exp (Real.exp 1 * u - m) := by
  by_cases hm : m = 0
  · subst hm
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, CharP.cast_eq_zero, sub_zero]
    exact Real.one_le_exp (by positivity)
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    have hpow_fac : (m : ℝ) ^ m / Nat.factorial m ≤ Real.exp m := by
      simpa using Real.pow_div_factorial_le_exp (m : ℝ) hm_pos.le m
    have h_inv_fac : (1 : ℝ) / Nat.factorial m ≤ (Real.exp 1 / m) ^ m := by
      rw [div_pow, ← Real.exp_natCast_mul, mul_one]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (m : ℝ) ^ m ≤ Real.exp m * (Nat.factorial m : ℝ) :=
        (div_le_iff₀ (by positivity)).1 hpow_fac
      linarith
    have h_lin : Real.exp 1 * u / m ≤ Real.exp (Real.exp 1 * u / m - 1) := by
      have h := Real.add_one_le_exp (Real.exp 1 * u / m - 1)
      linarith
    have h_pow : (Real.exp 1 * u / m) ^ m ≤ Real.exp (Real.exp 1 * u - m) := by
      have h1 : (Real.exp 1 * u / m) ^ m ≤ (Real.exp (Real.exp 1 * u / m - 1)) ^ m :=
        pow_le_pow_left₀ (by positivity) h_lin m
      rw [← Real.exp_natCast_mul] at h1
      have hexp_eq : (m : ℝ) * (Real.exp 1 * u / m - 1) = Real.exp 1 * u - m := by
        field_simp [hm_pos.ne']
      rwa [hexp_eq] at h1
    calc u ^ m / Nat.factorial m
        = u ^ m * (1 / Nat.factorial m) := by ring
      _ ≤ u ^ m * (Real.exp 1 / m) ^ m := by gcongr
      _ = (Real.exp 1 * u / m) ^ m := by
          rw [← mul_pow]
          congr 1
          ring
      _ ≤ Real.exp (Real.exp 1 * u - m) := h_pow

/-- **Conventional Nearest-Neighbor Lieb–Robinson Bound (Factorial Form)**:
for $0 \le x \le y < N$ and $t \ge 0$,
$\lVert \mathcal{P}_{\ge y}(\alpha_H(t)(A_x)) \rVert \le
2 \lVert A_x \rVert \frac{(4Jt)^{y - x}}{(y - x)!}$. -/
theorem liebRobinson_factorial {N d : ℕ} (C : NearestNeighborChain N d)
    {x y : Fin N} (hxy : x ≤ y) {A_x : SpinChainOp N d}
    (hAx : IsSupportedOn ({x} : Finset (Fin N)) A_x) {t : ℝ} (ht : 0 ≤ t) :
    lrWeight C.hamiltonian A_x y t ≤
      2 * ‖A_x‖ * (4 * C.J * t) ^ (y.val - x.val) / Nat.factorial (y.val - x.val) := by
  rw [lrWeight_eq_lrRevWeight C.continuous_hamiltonian C.adjoint_hamiltonian t A_x y]
  let g : ℕ → ℝ → ℝ := fun r s ↦ lrRevWeight C.hamiltonian t A_x ((x : ℤ) + r) s
  have hg_eq : lrRevWeight C.hamiltonian t A_x y t = g (y.val - x.val) t := by
    simp only [g]
    have hidx : ((x : ℤ) + ((y.val - x.val : ℕ) : ℤ)) = (y : ℤ) := by omega
    rw [hidx]
  rw [hg_eq]
  refine nested_integral_factorial_bound g (by have := C.hJ; positivity) ht ?_ ?_ ?_
  · intro r _
    exact continuous_lrRevWeight C.continuous_hamiltonian t A_x ((x : ℤ) + r)
  · intro s _
    exact lrRevWeight_le C.continuous_hamiltonian C.adjoint_hamiltonian t A_x x s
  · intro r hr s hs
    have hjN : x.val + r + 1 < N := by omega
    let j : Fin N := ⟨x.val + r, by omega⟩
    have hj_eq : ((x : ℤ) + (r : ℤ) + 1) = (j : ℤ) + 1 := by
      simp only [j]
      omega
    have hk_eq : ((x : ℤ) + (r : ℤ)) = (j : ℤ) := by
      simp only [j]
      omega
    have hstep := C.lrRevWeight_succ_le_integral t (x := x) (j := j) hAx (k := (j : ℤ)) le_rfl
      (Fin.mk_le_mk.2 (Nat.le_add_right x.val r)) hjN hs.1
    dsimp only [g]
    push_cast
    rw [← add_assoc, hj_eq, hk_eq]
    exact hstep

/-- **Conventional Nearest-Neighbor Lieb–Robinson Bound (Exponential Form)**:
for $0 \le x \le y < N$ and $t \ge 0$,
$\lVert \mathcal{P}_{\ge y}(\alpha_H(t)(A_x)) \rVert \le
2 \lVert A_x \rVert \exp(4eJt - (y - x))$. -/
theorem liebRobinson_exp {N d : ℕ} (C : NearestNeighborChain N d)
    {x y : Fin N} (hxy : x ≤ y) {A_x : SpinChainOp N d}
    (hAx : IsSupportedOn ({x} : Finset (Fin N)) A_x) {t : ℝ} (ht : 0 ≤ t) :
    lrWeight C.hamiltonian A_x y t ≤
      2 * ‖A_x‖ * Real.exp (4 * Real.exp 1 * C.J * t - ((y.val - x.val : ℕ) : ℝ)) := by
  have hfac := liebRobinson_factorial C hxy hAx ht
  have hexp := pow_div_factorial_le_exp_mul_sub (by have := C.hJ; positivity : 0 ≤ 4 * C.J * t)
    (y.val - x.val)
  have hmul : 2 * ‖A_x‖ * ((4 * C.J * t) ^ (y.val - x.val) / Nat.factorial (y.val - x.val)) ≤
      2 * ‖A_x‖ * Real.exp (Real.exp 1 * (4 * C.J * t) - ((y.val - x.val : ℕ) : ℝ)) := by
    gcongr
  refine hfac.trans ?_
  calc 2 * ‖A_x‖ * (4 * C.J * t) ^ (y.val - x.val) / Nat.factorial (y.val - x.val)
      = 2 * ‖A_x‖ * ((4 * C.J * t) ^ (y.val - x.val) / Nat.factorial (y.val - x.val)) := by ring
    _ ≤ 2 * ‖A_x‖ * Real.exp (Real.exp 1 * (4 * C.J * t) - ((y.val - x.val : ℕ) : ℝ)) := hmul
    _ = 2 * ‖A_x‖ * Real.exp (4 * Real.exp 1 * C.J * t - ((y.val - x.val : ℕ) : ℝ)) := by
        rw [show Real.exp 1 * (4 * C.J * t) = 4 * Real.exp 1 * C.J * t by ring]

/-- **Linear-Response Commutator Bound**: for any single-site observable $B_y$ on $\{y\}$ and
normalized state $\psi \in \mathrm{SpinChainSpace}\,N\,d$ ($\lVert \psi \rVert = 1$),
$\lvert \langle \psi, [\alpha_H(t)(A_x), B_y]\psi \rangle_{\mathbb{C}} \rvert \le
\lVert [\alpha_H(t)(A_x), B_y] \rVert \le
2 \lVert \mathcal{P}_{\ge y}(\alpha_H(t)(A_x)) \rVert \lVert B_y \rVert$. -/
theorem liebRobinson_linearResponse {N d : ℕ} (H : ℝ → SpinChainOp N d)
    (y : Fin N) (A_x B_y : SpinChainOp N d) (hBy : IsSupportedOn ({y} : Finset (Fin N)) B_y)
    (t : ℝ) (ψ : SpinChainSpace N d) (hψ : ‖ψ‖ = 1) :
    ‖⟪ψ, ⁅heisenbergEvol H t A_x, B_y⁆ ψ⟫_ℂ‖ ≤
      ‖⁅heisenbergEvol H t A_x, B_y⁆‖ ∧
    ‖⁅heisenbergEvol H t A_x, B_y⁆‖ ≤ 2 * lrWeight H A_x y t * ‖B_y‖ := by
  have hy_sub : ({y} : Finset (Fin N)) ⊆ geSites N y := by
    intro i hi
    rw [Finset.mem_singleton] at hi
    subst hi
    simp
  have hlie : ⁅heisenbergEvol H t A_x, B_y⁆ =
      ⁅projSuperop (geSites N y) (heisenbergEvol H t A_x), B_y⁆ :=
    (projSuperop_lie_of_subset hy_sub hBy (heisenbergEvol H t A_x)).symm
  constructor
  · calc ‖⟪ψ, ⁅heisenbergEvol H t A_x, B_y⁆ ψ⟫_ℂ‖
        ≤ ‖ψ‖ * ‖⁅heisenbergEvol H t A_x, B_y⁆ ψ‖ := norm_inner_le_norm _ _
      _ ≤ ‖ψ‖ * (‖⁅heisenbergEvol H t A_x, B_y⁆‖ * ‖ψ‖) := by
          gcongr
          exact ContinuousLinearMap.le_opNorm _ _
      _ = ‖⁅heisenbergEvol H t A_x, B_y⁆‖ := by rw [hψ]; ring
  · rw [hlie]
    set P := projSuperop (geSites N y) (heisenbergEvol H t A_x)
    change ‖P * B_y - B_y * P‖ ≤ 2 * ‖P‖ * ‖B_y‖
    calc ‖P * B_y - B_y * P‖
        ≤ ‖P * B_y‖ + ‖B_y * P‖ := norm_sub_le _ _
      _ ≤ ‖P‖ * ‖B_y‖ + ‖B_y‖ * ‖P‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = 2 * ‖P‖ * ‖B_y‖ := by ring

/-- Concrete non-vacuous witness of a 4-site qubit nearest-neighbor spin chain with nontrivial
interaction strength `J = 1`, non-commuting Pauli-$Z$ local fields, and strictly positive
Heisenberg commutator norm. -/
theorem exists_nonvacuous_nearestNeighborChain :
    ∃ (C : NearestNeighborChain 4 2) (A₀ B₀ : SpinChainOp 4 2),
      C.J = 1 ∧
      IsSupportedOn ({0} : Finset (Fin 4)) A₀ ∧
      IsSupportedOn ({0} : Finset (Fin 4)) B₀ ∧
      ⁅A₀, B₀⁆ ≠ 0 ∧
      lrWeight C.hamiltonian A₀ 3 0 = 0 := by
  let zLocal : LocalOp 2 :=
    mkBoundedOp
      (fun φ ↦ WithLp.toLp 2 (fun b : Fin 2 ↦ if b = 0 then φ.ofLp 0 else -φ.ofLp 1))
      (fun φ ψ ↦ by ext b; fin_cases b <;> simp [add_comm])
      (fun c φ ↦ by ext b; fin_cases b <;> simp)
  let xLocal : LocalOp 2 :=
    mkBoundedOp
      (fun φ ↦ WithLp.toLp 2 (fun b : Fin 2 ↦ if b = 0 then φ.ofLp 1 else φ.ofLp 0))
      (fun φ ψ ↦ by ext b; fin_cases b <;> simp)
      (fun c φ ↦ by ext b; fin_cases b <;> simp)
  have hz_sa : zLocal.adjoint = zLocal := by
    apply ContinuousLinearMap.ext
    intro φ
    apply ext_inner_right ℂ
    intro ψ
    rw [ContinuousLinearMap.adjoint_inner_left, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp [zLocal]
  have hx_sa : xLocal.adjoint = xLocal := by
    apply ContinuousLinearMap.ext
    intro φ
    apply ext_inner_right ℂ
    intro ψ
    rw [ContinuousLinearMap.adjoint_inner_left, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp [xLocal]
    ring
  have hx_norm : ‖xLocal‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ ↦ ?_
    rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    simp [EuclideanSpace.norm_sq_eq, xLocal, Fin.sum_univ_two, add_comm]
  let C : NearestNeighborChain 4 2 :=
    { J := 1
      hJ := zero_le_one
      bond := fun j _ ↦ embedSiteOp ⟨j.val, by omega⟩ xLocal
      hbond_cont := fun _ ↦ continuous_const
      hbond_sa := fun j _ ↦ by rw [← embedSiteOp_adjoint, hx_sa]
      hbond_supp := fun j _ ↦ (isSupportedOn_embedSiteOp ⟨j.val, by omega⟩ xLocal).mono
        (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _))
      hbond_norm := fun j _ ↦ by
        rw [norm_embedSiteOp]
        exact hx_norm
      localOp := fun _ ↦ zLocal
      hlocal_sa := fun _ ↦ hz_sa
      field := fun j ↦ (j.val : ℝ) + 1 }
  refine ⟨C, embedSiteOp 0 xLocal, embedSiteOp 0 zLocal, rfl,
    isSupportedOn_embedSiteOp 0 xLocal, isSupportedOn_embedSiteOp 0 zLocal, ?_, ?_⟩
  · intro hcomm
    let cfg₀ : Fin 4 → Fin 2 := fun _ ↦ 0
    let cfg₁ : Fin 4 → Fin 2 := Function.update cfg₀ 0 1
    have hme := congr_arg (fun A : SpinChainOp 4 2 ↦ ⟪chainKet cfg₀, A (chainKet cfg₁)⟫_ℂ) hcomm
    have hXZ : ⟪chainKet cfg₀,
        (embedSiteOp (N := 4) 0 xLocal * embedSiteOp (N := 4) 0 zLocal) (chainKet cfg₁)⟫_ℂ =
        -1 := by
      rw [← embedSiteOp_mul, matrixElem_embedSiteOp, ite_eq_left]
      · have hmul : (xLocal * zLocal) (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) =
            - xLocal (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) := by
          ext b
          fin_cases b <;> simp [xLocal, zLocal]
        have hc0 : cfg₀ 0 = 0 := rfl
        have hc1 : cfg₁ 0 = 1 := rfl
        rw [hc0, hc1, hmul, inner_neg_right, EuclideanSpace.inner_single_left]
        simp [xLocal]
      · intro i hi
        simp [cfg₁, hi]
    have hZX : ⟪chainKet cfg₀,
        (embedSiteOp (N := 4) 0 zLocal * embedSiteOp (N := 4) 0 xLocal) (chainKet cfg₁)⟫_ℂ =
        1 := by
      rw [← embedSiteOp_mul, matrixElem_embedSiteOp, ite_eq_left]
      · have hmul : (zLocal * xLocal) (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) =
            EuclideanSpace.single (0 : Fin 2) (1 : ℂ) := by
          ext b
          fin_cases b <;> simp [xLocal, zLocal]
        have hc0 : cfg₀ 0 = 0 := rfl
        have hc1 : cfg₁ 0 = 1 := rfl
        rw [hc0, hc1, hmul, EuclideanSpace.inner_single_left]
        simp
      · intro i hi
        simp [cfg₁, hi]
    have hzero : (-1 : ℂ) - 1 = 0 := by
      have : ⟪chainKet cfg₀,
          (embedSiteOp (N := 4) 0 xLocal * embedSiteOp (N := 4) 0 zLocal -
            embedSiteOp (N := 4) 0 zLocal * embedSiteOp (N := 4) 0 xLocal)
            (chainKet cfg₁)⟫_ℂ = 0 := by
        simpa [Ring.lie_def] using hme
      rw [sub_apply, inner_sub_right, hXZ, hZX] at this
      exact this
    norm_num at hzero
  · rw [lrWeight, heisenbergEvol_zero]
    have hdisj : Disjoint (geSites 4 3) ({0} : Finset (Fin 4)) :=
      disjoint_singleton_geSites (by decide)
    rw [projSuperop_eq_zero_of_disjoint hdisj (isSupportedOn_embedSiteOp 0 xLocal), norm_zero]

end NestedBoundsAndMainTheorem

end PaperLib.QuantumInformation
