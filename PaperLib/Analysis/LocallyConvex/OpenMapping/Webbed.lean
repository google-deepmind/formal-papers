module

public import Mathlib.Analysis.LocallyConvex.AbsConvex
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.Analysis.LocallyConvex.FinalTopology

import Mathlib.Analysis.RCLike.Lemmas
import TauCeti.Analysis.LocallyConvex.WithSeminorms

/-!
# De Wilde Completing Webs and Permanence of Webbed Spaces

This module defines absolutely convex completing webs (`CompletingWeb`), strands along index
sequences, and webbed topological vector spaces (`WebbedSpace`), and establishes permanence of
webbedness under complete first-countable polynormable (Fréchet) spaces, closed subspaces,
continuous linear surjections, countable unions of continuous linear images, and countable locally
convex inductive limits.

## Main declarations

- `CompletingWeb`, `CompletingWeb.strand`, `CompletingWeb.strand_apply`,
  `CompletingWeb.strand_succ_subset`, `WebbedSpace`, `webbedSpace_iff`: absolutely convex
  completing webs, nested strands, and webbed spaces.
- `CompletingWeb.ofCountableSeminorms`, `CompletingWeb.ofCountableSeminorms_sets`,
  `WebbedSpace.of_complete_firstCountable_polynormable`: completing webs on complete
  first-countable polynormable (Fréchet) spaces.
- `CompletingWeb.comapSubmodule`, `CompletingWeb.comapSubmodule_sets`,
  `WebbedSpace.submodule_of_isClosed`: closed-subspace permanence of webbed spaces.
- `CompletingWeb.mapSurjective`, `CompletingWeb.mapSurjective_sets`,
  `WebbedSpace.of_continuous_surjective`: continuous-surjection permanence of webbed spaces.
- `CompletingWeb.ofCountableUnion`, `CompletingWeb.ofCountableUnion_sets`,
  `WebbedSpace.of_iUnion_range_eq_univ`, `TauCeti.FinalLocallyConvexTopology.webbedSpace_nat`:
  countable-union and countable locally convex inductive-limit permanence of webbed spaces.
-/

@[expose] public section

open Filter Function Set Topology
open scoped ComplexOrder Pointwise

section InternalHelpers

private lemma AbsConvex.linear_image {𝕜 E F : Type*} [SeminormedRing 𝕜] [PartialOrder 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    {s : Set E} (hs : AbsConvex 𝕜 s) (f : E →ₗ[𝕜] F) : AbsConvex 𝕜 (f '' s) :=
  ⟨by rintro c hc _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨c • x, hs.1 c hc (smul_mem_smul_set hx), f.map_smul c x⟩,
   hs.2.linear_image f⟩

private lemma AbsConvex.linear_preimage {𝕜 E F : Type*} [SeminormedRing 𝕜] [PartialOrder 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    {s : Set F} (hs : AbsConvex 𝕜 s) (f : E →ₗ[𝕜] F) : AbsConvex 𝕜 (f ⁻¹' s) :=
  ⟨hs.1.mulActionHom_preimage f.toMulActionHom, hs.2.linear_preimage f⟩

end InternalHelpers

section Definitions

/-- An *absolutely convex completing web* on a topological module $E$ over $\mathbb{K}$ assigns to
each nonempty tuple $(n_0, \dots, n_k) \in \mathbb{N}^{k+1}$ ($k \in \mathbb{N}$) an absolutely
convex subset $C_{n_0, \dots, n_k} \subseteq E$ satisfying top-level and stepwise countable
exhaustion and series completeness along every strand $W_k(s) = C_{s(0), \dots, s(k)}$. -/
structure CompletingWeb (𝕜 E : Type*) [SeminormedRing 𝕜] [PartialOrder 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] where
  /-- Web set assigned to each tuple `t : Fin (k + 1) → ℕ` of length `k + 1`. -/
  sets : ∀ k : ℕ, (Fin (k + 1) → ℕ) → Set E
  /-- Every web set is absolutely convex over `𝕜`. -/
  absConvex : ∀ (k : ℕ) (t : Fin (k + 1) → ℕ), AbsConvex 𝕜 (sets k t)
  /-- Top-level covering `⋃ n₀, C_(n₀) = univ`. -/
  iUnion_zero : (⋃ n₀ : ℕ, sets 0 (fun _ ↦ n₀)) = univ
  /-- Stepwise covering `C_(n₀, …, n_k) = ⋃ n, C_(n₀, …, n_k, n)`. -/
  iUnion_succ : ∀ (k : ℕ) (t : Fin (k + 1) → ℕ),
    (⋃ n : ℕ, sets (k + 1) (Fin.snoc t n)) = sets k t
  /-- Strand series completeness with positive scaling weights `lam k > 0`. -/
  exists_pos_summable : ∀ s : ℕ → ℕ, ∃ lam : ℕ → ℝ, (∀ k, 0 < lam k) ∧
    ∀ (y : ℕ → E) (α : ℕ → 𝕜),
      (∀ k, y k ∈ sets k (fun i ↦ s i)) → (∀ k, ‖α k‖ ≤ lam k) →
        ∃ v : E, HasSum (fun k ↦ α k • y k) v

section CompletingWebStrand
variable {𝕜 E : Type*} [SeminormedRing 𝕜] [PartialOrder 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- The $k$-th *strand* set $W_k(s) = C_{s(0), \dots, s(k)}$ of a completing web along an index
sequence $s \colon \mathbb{N} \to \mathbb{N}$. -/
def CompletingWeb.strand (W : CompletingWeb 𝕜 E) (s : ℕ → ℕ) (k : ℕ) : Set E :=
  W.sets k (fun i ↦ s i)

/-- Evaluation of the $k$-th strand set `W.strand s k`. -/
@[simp, grind =] lemma CompletingWeb.strand_apply (W : CompletingWeb 𝕜 E) (s : ℕ → ℕ) (k : ℕ) :
    W.strand s k = W.sets k (fun i ↦ s i) := rfl

/-- Successive sets along any strand of a completing web are nested:
$W_{k+1}(s) \subseteq W_k(s)$. -/
theorem CompletingWeb.strand_succ_subset (W : CompletingWeb 𝕜 E) (s : ℕ → ℕ) (k : ℕ) :
    W.strand s (k + 1) ⊆ W.strand s k := by
  rw [W.strand_apply, W.strand_apply, ← W.iUnion_succ k (fun i ↦ s i)]
  refine subset_iUnion_of_subset (s (k + 1)) ?_
  have heq : Fin.snoc (fun i : Fin (k + 1) ↦ s i) (s (k + 1)) = fun i : Fin (k + 2) ↦ s i :=
    funext (Fin.lastCases (by simp [Fin.snoc_last]) fun j ↦ by simp [Fin.snoc_castSucc])
  rw [heq]

end CompletingWebStrand

/-- A topological module $E$ over $\mathbb{K}$ is *webbed* if it admits an absolutely convex
completing web. -/
class WebbedSpace (𝕜 E : Type*) [SeminormedRing 𝕜] [PartialOrder 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] : Prop where
  /-- Existence of an absolutely convex completing web on `E`. -/
  nonempty_completingWeb : Nonempty (CompletingWeb 𝕜 E)

/-- Characterization of `WebbedSpace 𝕜 E` via nonemptiness of `CompletingWeb 𝕜 E`. -/
theorem webbedSpace_iff (𝕜 E : Type*) [SeminormedRing 𝕜] [PartialOrder 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] :
    WebbedSpace 𝕜 E ↔ Nonempty (CompletingWeb 𝕜 E) :=
  ⟨fun h ↦ h.nonempty_completingWeb, fun h ↦ ⟨h⟩⟩

end Definitions

section WebbedPermanence

section CountableSeminorms
variable {𝕜 E : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
  [UniformSpace E] [IsUniformAddGroup E] [CompleteSpace E]

/-- Explicit completing web on a complete space generated by a countable family of seminorms. -/
noncomputable def CompletingWeb.ofCountableSeminorms
    {p : ℕ → Seminorm 𝕜 E} (hp : WithSeminorms p) : CompletingWeb 𝕜 E where
  sets k t := ⋂ j : Fin (k + 1), (p j).closedBall 0 ((t j : ℝ) + 1)
  absConvex k t := by
    exact AbsConvex.iInter fun j ↦
      ⟨(p j).balanced_closedBall_zero _,
       convex_RCLike_iff_convex_real.mpr ((p j).convex_closedBall 0 _)⟩
  iUnion_zero := eq_univ_of_forall fun x ↦
    let ⟨n₀, hn₀⟩ := exists_nat_ge (p 0 x)
    mem_iUnion.mpr ⟨n₀, mem_iInter.mpr fun j ↦ by
      fin_cases j; rw [Seminorm.mem_closedBall_zero]; exact hn₀.trans (lt_add_one _).le⟩
  iUnion_succ k t := by
    ext x; simp only [mem_iUnion, mem_iInter, Seminorm.mem_closedBall_zero]
    refine ⟨fun ⟨n, hn⟩ j ↦ by simpa [Fin.snoc_castSucc] using hn j.castSucc, fun hx ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (p (k + 1) x)
    exact ⟨n, Fin.lastCases (by simpa [Fin.snoc_last] using hn.trans (lt_add_one _).le)
      fun i ↦ by simpa [Fin.snoc_castSucc] using hx i⟩
  exists_pos_summable s := by
    refine ⟨fun k ↦ (1 / 2 : ℝ) ^ k * ((s k : ℝ) + 1)⁻¹, fun k ↦ by positivity,
      fun y α hy hα ↦ ?_⟩
    suffices hsum : Summable (fun k ↦ α k • y k) from ⟨_, hsum.hasSum⟩
    refine hp.summable_of_summable_seminorm fun m ↦ ?_
    rw [← summable_nat_add_iff m]
    have hmaj : Summable (fun j : ℕ ↦ ((s m : ℝ) + 1) * (1 / 2 : ℝ) ^ (j + m)) :=
      (summable_geometric_two.comp_injective (add_left_injective m)).mul_left _
    refine Summable.of_nonneg_of_le (fun j ↦ apply_nonneg (p m) _) (fun j ↦ ?_) hmaj
    have hy_mem : p m (y (j + m)) ≤ (s m : ℝ) + 1 := by
      have h1 := mem_iInter.mp (hy (j + m)) ⟨m, Nat.lt_succ_of_le (Nat.le_add_left m j)⟩
      simpa [Seminorm.mem_closedBall_zero] using h1
    have hα_le : ‖α (j + m)‖ ≤ (1 / 2 : ℝ) ^ (j + m) := by
      have hinv : ((s (j + m) : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      exact (hα (j + m)).trans (mul_le_of_le_one_right (by positivity) hinv)
    rw [map_smul_eq_mul, mul_comm ((s m : ℝ) + 1)]
    exact mul_le_mul hα_le hy_mem (apply_nonneg _ _) (by positivity)

/-- Web sets of `CompletingWeb.ofCountableSeminorms hp`. -/
@[simp, grind =] lemma CompletingWeb.ofCountableSeminorms_sets
    {p : ℕ → Seminorm 𝕜 E} (hp : WithSeminorms p) (k : ℕ) (t : Fin (k + 1) → ℕ) :
    (CompletingWeb.ofCountableSeminorms hp).sets k t =
      ⋂ j : Fin (k + 1), (p j).closedBall 0 ((t j : ℝ) + 1) := rfl

/-- Every complete first-countable $\mathbb{K}$-polynormable topological vector space (in
particular, every Fréchet space) over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is webbed. -/
theorem WebbedSpace.of_complete_firstCountable_polynormable
    [FirstCountableTopology E] [PolynormableSpace 𝕜 E] : WebbedSpace 𝕜 E := by
  obtain ⟨u, hu_basis, -⟩ := IsTopologicalAddGroup.exists_antitone_basis_nhds_zero E
  choose sr hsr_pos hsr_sub using fun n ↦
    (PolynormableSpace.withSeminorms 𝕜 E).hasBasis_zero_ball.mem_iff.mp
      (hu_basis.mem_of_mem trivial)
  let q : ℕ → Seminorm 𝕜 E := fun n ↦ (sr n).2⁻¹.toNNReal • ((sr n).1.sup Subtype.val)
  refine ⟨⟨CompletingWeb.ofCountableSeminorms (SeminormFamily.withSeminorms_of_hasBasis q
    ⟨fun U ↦ ⟨fun hU ↦ ?_, fun ⟨V, hV, hVU⟩ ↦ mem_of_superset (SeminormFamily.basisSets_mem_nhds q
      (fun _ ↦ (Seminorm.continuous_finsetSup fun t _ ↦ t.property).const_smul _) V hV) hVU⟩⟩)⟩⟩
  obtain ⟨n, hnU⟩ := hu_basis.mem_iff.mp hU
  refine ⟨(q n).ball 0 1, SeminormFamily.basisSets_singleton_mem q n one_pos, ?_⟩
  rw [Seminorm.ball_smul _ (Real.toNNReal_pos.mpr (inv_pos.mpr (hsr_pos n))),
    Real.coe_toNNReal _ (inv_nonneg.mpr (hsr_pos n).le), one_div, inv_inv]
  exact (hsr_sub n).trans hnU

end CountableSeminorms

section SubmoduleAndSurjection
variable {𝕜 E G : Type*} [SeminormedRing 𝕜] [PartialOrder 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G]

/-- Restriction of a completing web to a closed $\mathbb{K}$-linear subspace $H \le E$. -/
def CompletingWeb.comapSubmodule (W : CompletingWeb 𝕜 E) (H : Submodule 𝕜 E)
    (hH : IsClosed (H : Set E)) : CompletingWeb 𝕜 H where
  sets k t := H.subtype ⁻¹' W.sets k t
  absConvex k t := by exact (W.absConvex k t).linear_preimage H.subtype
  iUnion_zero := by rw [← preimage_iUnion, W.iUnion_zero, preimage_univ]
  iUnion_succ k t := by rw [← preimage_iUnion, W.iUnion_succ]
  exists_pos_summable s := by
    obtain ⟨lam, hlam_pos, hlam_sum⟩ := W.exists_pos_summable s
    refine ⟨lam, hlam_pos, fun y α hy hα ↦ ?_⟩
    obtain ⟨v, hv⟩ := hlam_sum (fun k ↦ (y k : E)) α hy hα
    have hvH : v ∈ H := hH.mem_of_tendsto hv.tendsto_sum_nat
      (Eventually.of_forall fun n ↦ H.sum_mem fun k _ ↦ H.smul_mem (α k) (y k).property)
    exact ⟨⟨v, hvH⟩, (Topology.IsInducing.hasSum_iff (g := H.subtype)
      Topology.IsInducing.subtypeVal (fun k ↦ α k • y k) ⟨v, hvH⟩).mp hv⟩

/-- Web sets of the restricted web `W.comapSubmodule H hH`. -/
@[simp, grind =] lemma CompletingWeb.comapSubmodule_sets (W : CompletingWeb 𝕜 E) (H : Submodule 𝕜 E)
    (hH : IsClosed (H : Set E)) (k : ℕ) (t : Fin (k + 1) → ℕ) :
    (W.comapSubmodule H hH).sets k t = H.subtype ⁻¹' W.sets k t := rfl

/-- Every closed $\mathbb{K}$-linear subspace of a webbed space is webbed. -/
theorem WebbedSpace.submodule_of_isClosed [WebbedSpace 𝕜 E]
    (H : Submodule 𝕜 E) (hH : IsClosed (H : Set E)) : WebbedSpace 𝕜 H :=
  let ⟨W⟩ := WebbedSpace.nonempty_completingWeb (𝕜 := 𝕜) (E := E)
  ⟨⟨W.comapSubmodule H hH⟩⟩

/-- Pushforward of a completing web along a continuous $\mathbb{K}$-linear surjection. -/
def CompletingWeb.mapSurjective (W : CompletingWeb 𝕜 E) (T : E →ₗ[𝕜] G)
    (hT_cont : Continuous T) (hT_surj : Surjective T) : CompletingWeb 𝕜 G where
  sets k t := T '' W.sets k t
  absConvex k t := by exact (W.absConvex k t).linear_image T
  iUnion_zero := by rw [← image_iUnion, W.iUnion_zero, image_univ_of_surjective hT_surj]
  iUnion_succ k t := by rw [← image_iUnion, W.iUnion_succ]
  exists_pos_summable s := by
    obtain ⟨lam, hlam_pos, hlam_sum⟩ := W.exists_pos_summable s
    refine ⟨lam, hlam_pos, fun y α hy hα ↦ ?_⟩
    choose x hx hTx using hy
    obtain ⟨v, hv⟩ := hlam_sum x α hx hα
    have hmap : HasSum (fun k ↦ T (α k • x k)) (T v) := hv.map T hT_cont
    have heq : (fun k ↦ T (α k • x k)) = fun k ↦ α k • y k :=
      funext fun k ↦ (T.map_smul (α k) (x k)).trans (congr_arg _ (hTx k))
    exact ⟨T v, heq ▸ hmap⟩

/-- Web sets of the pushforward web `W.mapSurjective T hT_cont hT_surj`. -/
@[simp, grind =] lemma CompletingWeb.mapSurjective_sets (W : CompletingWeb 𝕜 E) (T : E →ₗ[𝕜] G)
    (hT_cont : Continuous T) (hT_surj : Surjective T) (k : ℕ) (t : Fin (k + 1) → ℕ) :
    (W.mapSurjective T hT_cont hT_surj).sets k t = T '' W.sets k t := rfl

/-- Every topological module receiving a continuous $\mathbb{K}$-linear surjection from a webbed
space is webbed. -/
theorem WebbedSpace.of_continuous_surjective [WebbedSpace 𝕜 E]
    (T : E →ₗ[𝕜] G) (hT_cont : Continuous T) (hT_surj : Surjective T) : WebbedSpace 𝕜 G :=
  let ⟨W⟩ := WebbedSpace.nonempty_completingWeb (𝕜 := 𝕜) (E := E)
  ⟨⟨W.mapSurjective T hT_cont hT_surj⟩⟩

end SubmoduleAndSurjection

section CountableUnion
variable {𝕜 L : Type*} {E : ℕ → Type*} [NormedField 𝕜] [PartialOrder 𝕜]
  [AddCommGroup L] [Module 𝕜 L] [TopologicalSpace L]
  [∀ m, AddCommGroup (E m)] [∀ m, Module 𝕜 (E m)] [∀ m, TopologicalSpace (E m)]

/-- Completing web on a space covered by countably many continuous linear images of webbed
spaces. -/
noncomputable def CompletingWeb.ofCountableUnion
    (W : ∀ m, CompletingWeb 𝕜 (E m)) (ι : ∀ m, E m →L[𝕜] L)
    (hcov : (⋃ m : ℕ, Set.range (ι m)) = univ) :
    CompletingWeb 𝕜 L where
  sets k t :=
    ι (Nat.unpair (t 0)).1 ''
      (W (Nat.unpair (t 0)).1).sets k (Fin.cases (Nat.unpair (t 0)).2 (fun j : Fin k ↦ t j.succ))
  absConvex k t := by
    exact ((W _).absConvex k _).linear_image (ι (Nat.unpair (t 0)).1).toLinearMap
  iUnion_zero := eq_univ_of_forall fun x ↦ by
    obtain ⟨m, y, rfl⟩ := mem_iUnion.mp (hcov.symm ▸ mem_univ x)
    obtain ⟨n₀, hyn₀⟩ := mem_iUnion.mp ((W m).iUnion_zero.symm ▸ mem_univ y)
    refine mem_iUnion.mpr ⟨Nat.pair m n₀, ?_⟩
    dsimp only; rw [Nat.unpair_pair m n₀]; refine mem_image_of_mem (ι m) ?_
    convert hyn₀ using 2; ext i; fin_cases i; rfl
  iUnion_succ k t := by
    let p := Nat.unpair (t 0)
    let t' : Fin (k + 1) → ℕ := Fin.cases p.2 (fun j : Fin k ↦ t j.succ)
    have h0 : ∀ n : ℕ, (Fin.snoc (α := fun _ ↦ ℕ) t n) 0 = t 0 :=
      fun n ↦ Fin.snoc_castSucc (α := fun _ ↦ ℕ) n t 0
    have hstep : ∀ n : ℕ,
        ι (Nat.unpair (Fin.snoc (α := fun _ ↦ ℕ) t n 0)).1 ''
          (W (Nat.unpair (Fin.snoc (α := fun _ ↦ ℕ) t n 0)).1).sets (k + 1)
            (Fin.cases (Nat.unpair (Fin.snoc (α := fun _ ↦ ℕ) t n 0)).2
              (fun j : Fin (k + 1) ↦ Fin.snoc (α := fun _ ↦ ℕ) t n j.succ)) =
        ι p.1 '' (W p.1).sets (k + 1) (Fin.snoc t' n) := fun n ↦ by
      rw [h0 n]; congr 2; ext i; refine Fin.cases ?_ (Fin.lastCases ?_ fun r ↦ ?_) i
      · change p.2 = Fin.snoc (α := fun _ ↦ ℕ) t' n (0 : Fin (k + 1)).castSucc
        rw [Fin.snoc_castSucc]; rfl
      · change Fin.snoc (α := fun _ ↦ ℕ) t n (.last _) = Fin.snoc (α := fun _ ↦ ℕ) t' n (.last _)
        rw [Fin.snoc_last, Fin.snoc_last]
      · change Fin.snoc (α := fun _ ↦ ℕ) t n r.succ.castSucc =
          Fin.snoc (α := fun _ ↦ ℕ) t' n r.succ.castSucc
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl
    rw [iUnion_congr hstep, ← image_iUnion, (W p.1).iUnion_succ k t']
  exists_pos_summable s := by
    let p := Nat.unpair (s 0)
    let s' : ℕ → ℕ := fun j ↦ if j = 0 then p.2 else s j
    obtain ⟨lam, hlam_pos, hlam_sum⟩ := (W p.1).exists_pos_summable s'
    refine ⟨lam, hlam_pos, fun y α hy hα ↦ ?_⟩
    have hy' : ∀ k : ℕ, y k ∈ ι p.1 '' (W p.1).sets k (fun i ↦ s' i) := fun k ↦ by
      have heq_t : (Fin.cases p.2 (fun j : Fin k ↦ s j.succ) : Fin (k + 1) → ℕ) =
          fun i : Fin (k + 1) ↦ s' i := by
        ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
      exact heq_t ▸ hy k
    choose z hz hiz using hy'
    obtain ⟨v, hv⟩ := hlam_sum z α hz hα
    have hmap : HasSum (fun k ↦ ι p.1 (α k • z k)) (ι p.1 v) := hv.map (ι p.1) (ι p.1).continuous
    have heq : (fun k ↦ ι p.1 (α k • z k)) = fun k ↦ α k • y k :=
      funext fun k ↦ ((ι p.1).map_smul _ _).trans (congr_arg _ (hiz k))
    exact ⟨ι p.1 v, heq ▸ hmap⟩

/-- Web sets of `CompletingWeb.ofCountableUnion W ι hcov`. -/
@[simp, grind =] lemma CompletingWeb.ofCountableUnion_sets
    (W : ∀ m, CompletingWeb 𝕜 (E m)) (ι : ∀ m, E m →L[𝕜] L)
    (hcov : (⋃ m : ℕ, Set.range (ι m)) = univ) (k : ℕ) (t : Fin (k + 1) → ℕ) :
    (CompletingWeb.ofCountableUnion W ι hcov).sets k t =
      ι (Nat.unpair (t 0)).1 ''
        (W (Nat.unpair (t 0)).1).sets k
          (Fin.cases (Nat.unpair (t 0)).2 (fun j : Fin k ↦ t j.succ)) := rfl

/-- Any topological module covered by a countable family of continuous $\mathbb{K}$-linear
images of webbed spaces is webbed. -/
theorem WebbedSpace.of_iUnion_range_eq_univ [∀ m, WebbedSpace 𝕜 (E m)]
    (ι : ∀ m, E m →L[𝕜] L) (hcov : (⋃ m : ℕ, Set.range (ι m)) = univ) :
    WebbedSpace 𝕜 L := by
  have hex : ∀ m, ∃ W : CompletingWeb 𝕜 (E m), True := fun m ↦
    let ⟨W⟩ := WebbedSpace.nonempty_completingWeb (𝕜 := 𝕜) (E := E m); ⟨W, trivial⟩
  choose W _ using hex
  exact ⟨⟨CompletingWeb.ofCountableUnion W ι hcov⟩⟩

end CountableUnion

/-- Every countable locally convex inductive limit covered by webbed spaces over $\mathbb{R}$ is
webbed. -/
theorem TauCeti.FinalLocallyConvexTopology.webbedSpace_nat {E : ℕ → Type*} {L : Type*}
    [∀ m, AddCommGroup (E m)] [∀ m, Module ℝ (E m)] [∀ m, TopologicalSpace (E m)]
    [∀ m, WebbedSpace ℝ (E m)] [AddCommGroup L] [Module ℝ L]
    (f : ∀ m, E m →ₗ[ℝ] L) (hcov : (⋃ m : ℕ, Set.range (f m)) = univ) :
    @WebbedSpace ℝ L _ _ _ _ (TauCeti.finalLocallyConvexTopology f) := by
  let _ : TopologicalSpace L := TauCeti.finalLocallyConvexTopology f
  let ι : ∀ m, E m →L[ℝ] L := fun m ↦ ⟨f m, TauCeti.FinalLocallyConvexTopology.continuous f m⟩
  exact WebbedSpace.of_iUnion_range_eq_univ ι hcov

end WebbedPermanence
