module

public import PaperLib.Analysis.OperatorAlgebraClassification.NuclearIntertwining.Intertwining
public import Mathlib.Algebra.Colimit.DirectLimit
public import Mathlib.RingTheory.TwoSidedIdeal.Basic
public import TauCeti.Analysis.CStarAlgebra.Completion

import Mathlib.Analysis.CStarAlgebra.Hom
import TauCeti.Analysis.CStarAlgebra.Quotient

/-!
# Sequential Inductive Limits of Unital $C^*$-Algebras

Constructs the sequential inductive limit $\varinjlim (A_n, \varphi_n)$ of an arbitrary
universe-polymorphic sequence of unital complex $C^*$-algebras `A : ℕ → Type u` with connecting
unital $*$-homomorphisms `φ : ∀ n, A n →⋆ₐ[ℂ] A (n + 1)` as the separated $C^*$-completion
`CStarAlgebra.SeqInductiveLimit φ` of the algebraic direct limit `CStarAlgebra.SeqAlgLimit φ`
equipped with the asymptotic $C^*$-seminorm `⨅ k ≥ n, ‖seqConnect φ h x‖`.

## Main declarations

- **Connecting system**: `CStarAlgebra.seqConnect`, `CStarAlgebra.seqConnect_refl`,
  `CStarAlgebra.seqConnect_succ`, `CStarAlgebra.seqConnect_step`,
  `CStarAlgebra.seqConnect_trans`, `CStarAlgebra.seqConnect_apply_seqConnect`,
  `CStarAlgebra.instDirectedSystemSeqConnect`, `CStarAlgebra.norm_seqConnect_le`,
  `CStarAlgebra.seqConnect_injective`, `CStarAlgebra.seqConnect_isometry`.
- **Algebraic limit & asymptotic seminorm**: `CStarAlgebra.SeqAlgLimit`,
  `CStarAlgebra.seqStageSeminorm`, `CStarAlgebra.seqStageSeminorm_def`,
  `CStarAlgebra.seqStageSeminorm_le_norm`, `CStarAlgebra.seqStageSeminorm_connect`,
  `CStarAlgebra.seqStageSeminorm_zero`, `CStarAlgebra.seqStageSeminorm_eq_norm_of_injective`,
  `CStarAlgebra.SeqAlgLimit.ofStage`, `CStarAlgebra.SeqAlgLimit.ofStage_connect`,
  `CStarAlgebra.SeqAlgLimit.norm_star_mul_self`, `CStarAlgebra.SeqAlgLimit.lift`.
- **Completed inductive limit & universal property**: `CStarAlgebra.SeqInductiveLimit`,
  `CStarAlgebra.instCStarAlgebraSeqInductiveLimit`, `CStarAlgebra.SeqInductiveLimit.embed`,
  `CStarAlgebra.SeqInductiveLimit.embed_seqConnect`, `CStarAlgebra.SeqInductiveLimit.norm_embed`,
  `CStarAlgebra.SeqInductiveLimit.norm_embed_le`,
  `CStarAlgebra.SeqInductiveLimit.isometry_embed`,
  `CStarAlgebra.SeqInductiveLimit.injective_embed`,
  `CStarAlgebra.SeqInductiveLimit.dense_iUnion_range_embed`,
  `CStarAlgebra.SeqInductiveLimit.isInductiveLimitCocone`,
  `CStarAlgebra.SeqInductiveLimit.lift`, `CStarAlgebra.SeqInductiveLimit.lift_embed`,
  `CStarAlgebra.SeqInductiveLimit.hom_ext`, `CStarAlgebra.SeqInductiveLimit.existsUnique_lift`.
- **Closed ideals, nontriviality & witnesses**:
  `CStarAlgebra.SeqInductiveLimit.exists_comap_ne_bot_of_isClosed`,
  `CStarAlgebra.SeqInductiveLimit.nontrivial_of_injective`,
  `CStarAlgebra.nontrivial_seqInductiveLimit_constComplex`,
  `CStarAlgebra.seqInductiveLimit_constComplex_embed_one`.

## References

* Qingfei Pan, Kun Wang, *About the bound of the C* exponential length*, arXiv:1212.6809 (2012)
  (source licensed under CC-PDDC).
-/

public section
noncomputable section

open Filter UniformSpace
open scoped Topology

namespace CStarAlgebra

universe u

/-! ### Section 1: Connecting Homomorphisms -/

section ConnectingMaps

variable {A : ℕ → Type u} [∀ n, CStarAlgebra (A n)] (φ : ∀ n, A n →⋆ₐ[ℂ] A (n + 1))

/-- Iterated connecting unital $*$-homomorphism `A m →⋆ₐ[ℂ] A n` for `m ≤ n`, obtained by
composing the single-step unital $*$-homomorphisms `φ k : A k →⋆ₐ[ℂ] A (k + 1)`. -/
def seqConnect : ∀ {m n : ℕ}, m ≤ n → (A m →⋆ₐ[ℂ] A n)
  | _, 0, h => (Nat.le_zero.mp h) ▸ StarAlgHom.id ℂ (A 0)
  | m, n + 1, h =>
    if hmn : m = n + 1 then hmn ▸ StarAlgHom.id ℂ (A (n + 1))
    else (φ n).comp (seqConnect (Nat.le_of_lt_succ (lt_of_le_of_ne h hmn)))

/-- Self-connecting homomorphism `seqConnect φ (le_refl m)` is the identity. -/
@[simp]
lemma seqConnect_refl (m : ℕ) : seqConnect φ (le_refl m) = StarAlgHom.id ℂ (A m) := by
  cases m <;> simp [seqConnect]

/-- One-step connecting homomorphism `seqConnect φ (Nat.le_succ k)` equals `φ k`. -/
@[simp]
lemma seqConnect_succ (k : ℕ) : seqConnect φ (Nat.le_succ k) = φ k := by
  ext x
  simp [seqConnect]

/-- Rightward step decomposition of `seqConnect φ` across `m ≤ n ≤ n + 1`. -/
lemma seqConnect_step {m n : ℕ} (hmn : m ≤ n) :
    seqConnect φ (hmn.trans (Nat.le_succ n)) = (φ n).comp (seqConnect φ hmn) := by
  have hne : m ≠ n + 1 := by omega
  simp only [seqConnect, hne, ↓reduceDIte]

/-- Functoriality of connecting homomorphisms under composition. -/
lemma seqConnect_trans {m n k : ℕ} (hmn : m ≤ n) (hnk : n ≤ k) :
    (seqConnect φ hnk).comp (seqConnect φ hmn) = seqConnect φ (hmn.trans hnk) := by
  induction k generalizing m n with
  | zero =>
    obtain rfl := Nat.le_zero.mp hnk
    obtain rfl := Nat.le_zero.mp hmn
    rfl
  | succ k ih =>
    by_cases hnk' : n = k + 1
    · subst hnk'
      rw [seqConnect_refl]
      ext
      rfl
    · have hle : n ≤ k := Nat.le_of_lt_succ (lt_of_le_of_ne hnk hnk')
      have hmk' : m ≠ k + 1 := by omega
      simp only [seqConnect, hnk', ↓reduceDIte, hmk']
      exact StarAlgHom.ext fun x ↦ congrArg (φ k) (DFunLike.congr_fun (ih hmn hle) x)

/-- Evaluation form of `CStarAlgebra.seqConnect_trans`. -/
@[simp]
lemma seqConnect_apply_seqConnect {m n k : ℕ} (hmn : m ≤ n) (hnk : n ≤ k) (x : A m) :
    seqConnect φ hnk (seqConnect φ hmn x) = seqConnect φ (hmn.trans hnk) x :=
  DFunLike.congr_fun (seqConnect_trans φ hmn hnk) x

/-- The connecting homomorphisms `seqConnect φ` form a `DirectedSystem` indexed by `ℕ`. -/
instance instDirectedSystemSeqConnect :
    DirectedSystem A (fun _ _ h ↦ ⇑(seqConnect φ h)) where
  map_self _ x := by simp [seqConnect_refl]
  map_map _ _ _ h₁ h₂ x := seqConnect_apply_seqConnect φ h₁ h₂ x

/-- Every connecting unital $*$-homomorphism `seqConnect φ hmn` is norm-contractive. -/
theorem norm_seqConnect_le {m n : ℕ} (hmn : m ≤ n) (x : A m) :
    ‖seqConnect φ hmn x‖ ≤ ‖x‖ :=
  NonUnitalStarAlgHom.norm_apply_le (seqConnect φ hmn).toNonUnitalStarAlgHom x

/-- If every step `φ k` is injective, then every connecting homomorphism `seqConnect φ hmn`
is injective. -/
theorem seqConnect_injective {φ : ∀ n, A n →⋆ₐ[ℂ] A (n + 1)}
    (hφ : ∀ k, Function.Injective (φ k)) {m n : ℕ} (hmn : m ≤ n) :
    Function.Injective (seqConnect φ hmn) := by
  induction n with
  | zero =>
    obtain rfl := Nat.le_zero.mp hmn
    simpa using Function.injective_id
  | succ n ih =>
    by_cases h : m = n + 1
    · subst h
      simpa using Function.injective_id
    · have hle : m ≤ n := Nat.le_of_lt_succ (lt_of_le_of_ne hmn h)
      rw [← seqConnect_trans φ hle (Nat.le_succ n), seqConnect_succ]
      exact (hφ n).comp (ih hle)

/-- If every step `φ k` is injective, then every connecting homomorphism `seqConnect φ hmn`
is an isometry. -/
theorem seqConnect_isometry {φ : ∀ n, A n →⋆ₐ[ℂ] A (n + 1)}
    (hφ : ∀ k, Function.Injective (φ k)) {m n : ℕ} (hmn : m ≤ n) :
    Isometry (seqConnect φ hmn) :=
  NonUnitalStarAlgHom.isometry (seqConnect φ hmn).toNonUnitalStarAlgHom
    (seqConnect_injective hφ hmn)

/-- If every step `φ k` is injective, then every connecting homomorphism preserves norms. -/
theorem norm_seqConnect_of_injective {φ : ∀ n, A n →⋆ₐ[ℂ] A (n + 1)}
    (hφ : ∀ k, Function.Injective (φ k)) {m n : ℕ} (hmn : m ≤ n) (x : A m) :
    ‖seqConnect φ hmn x‖ = ‖x‖ :=
  NonUnitalStarAlgHom.norm_map (seqConnect φ hmn).toNonUnitalStarAlgHom
    (seqConnect_injective hφ hmn) x

end ConnectingMaps

/-! ### Section 2: Algebraic Direct Limit and Asymptotic $C^*$-Seminorm -/

section AlgebraicLimit

variable {A : ℕ → Type u} [∀ n, CStarAlgebra (A n)] (φ : ∀ n, A n →⋆ₐ[ℂ] A (n + 1))

/-- The algebraic direct limit $\varinjlim_n A_n$ of the sequential system `(A, φ)` built on
Mathlib's `DirectLimit` and carrying the asymptotic $C^*$-seminorm prior to completion. -/
abbrev SeqAlgLimit (φ : ∀ n, A n →⋆ₐ[ℂ] A (n + 1)) : Type u :=
  DirectLimit A (fun _ _ h ↦ seqConnect φ h)

/-- Asymptotic $C^*$-seminorm `⨅ k ≥ n, ‖seqConnect φ h x‖` on stage `n`. -/
def seqStageSeminorm {n : ℕ} (x : A n) : ℝ :=
  ⨅ k : {k : ℕ // n ≤ k}, ‖seqConnect φ k.property x‖

/-- Definitional unfolding of `CStarAlgebra.seqStageSeminorm`. -/
lemma seqStageSeminorm_def {n : ℕ} (x : A n) :
    seqStageSeminorm φ x = ⨅ k : {k : ℕ // n ≤ k}, ‖seqConnect φ k.property x‖ := by rfl

private lemma bddBelow_stageNorm {n : ℕ} (x : A n) :
    BddBelow (Set.range fun k : {k : ℕ // n ≤ k} ↦ ‖seqConnect φ k.property x‖) :=
  ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩

/-- The asymptotic seminorm is nonnegative. -/
lemma seqStageSeminorm_nonneg {n : ℕ} (x : A n) : 0 ≤ seqStageSeminorm φ x := by
  have : Nonempty {k : ℕ // n ≤ k} := ⟨⟨n, le_rfl⟩⟩
  exact le_ciInf fun _ ↦ norm_nonneg _

/-- The asymptotic seminorm is bounded above by the stage norm `‖x‖`. -/
lemma seqStageSeminorm_le_norm {n : ℕ} (x : A n) : seqStageSeminorm φ x ≤ ‖x‖ := by
  simpa [seqStageSeminorm, seqConnect_refl] using ciInf_le (bddBelow_stageNorm φ x) ⟨n, le_rfl⟩

private lemma tendsto_stageNormSeq {n : ℕ} (x : A n) :
    Tendsto (fun k : ℕ ↦ if h : n ≤ k then ‖seqConnect φ h x‖ else 0) atTop
      (𝓝 (seqStageSeminorm φ x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have : Nonempty {k : ℕ // n ≤ k} := ⟨⟨n, le_rfl⟩⟩
  obtain ⟨⟨k₀, hk₀⟩, hk₀_lt⟩ :=
    exists_lt_of_ciInf_lt (lt_add_of_pos_right (seqStageSeminorm φ x) hε)
  refine ⟨k₀, fun k hk ↦ ?_⟩
  have hnk : n ≤ k := hk₀.trans hk
  have hlo : seqStageSeminorm φ x ≤ ‖seqConnect φ hnk x‖ :=
    ciInf_le (bddBelow_stageNorm φ x) ⟨k, hnk⟩
  have hhi : ‖seqConnect φ hnk x‖ ≤ ‖seqConnect φ hk₀ x‖ := by
    rw [← seqConnect_apply_seqConnect φ hk₀ hk x]
    exact norm_seqConnect_le φ hk _
  simp only [hnk, ↓reduceDIte, Real.dist_eq]
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith

/-- The asymptotic seminorm is invariant under connecting homomorphisms. -/
@[simp]
lemma seqStageSeminorm_connect {m n : ℕ} (hmn : m ≤ n) (x : A m) :
    seqStageSeminorm φ (seqConnect φ hmn x) = seqStageSeminorm φ x :=
  tendsto_nhds_unique (tendsto_stageNormSeq φ (seqConnect φ hmn x)) <|
    (tendsto_stageNormSeq φ x).congr' <|
      eventually_atTop.mpr ⟨n, fun _ hnk ↦ by simp [hnk, hmn.trans hnk]⟩

/-- The asymptotic seminorm of `0` vanishes. -/
@[simp]
lemma seqStageSeminorm_zero (n : ℕ) : seqStageSeminorm φ (0 : A n) = 0 :=
  tendsto_nhds_unique (tendsto_stageNormSeq φ (0 : A n)) <|
    tendsto_const_nhds.congr' <| eventually_atTop.mpr ⟨n, fun _ hnk ↦ by simp [hnk]⟩

/-- When every connecting map `φ k` is injective, the asymptotic seminorm coincides with the
stage norm. -/
theorem seqStageSeminorm_eq_norm_of_injective {φ : ∀ n, A n →⋆ₐ[ℂ] A (n + 1)}
    (hφ : ∀ k, Function.Injective (φ k)) {n : ℕ} (x : A n) :
    seqStageSeminorm φ x = ‖x‖ := by
  have hconst : ∀ k : {k : ℕ // n ≤ k}, ‖seqConnect φ k.property x‖ = ‖x‖ := fun k ↦
    norm_seqConnect_of_injective hφ k.property x
  have : Nonempty {k : ℕ // n ≤ k} := ⟨⟨n, le_rfl⟩⟩
  simp [seqStageSeminorm_def, hconst]

namespace SeqAlgLimit

/-- Canonical stage inclusion `A n →⋆ₐ[ℂ] SeqAlgLimit φ` into the algebraic direct limit. -/
def ofStage (n : ℕ) : A n →⋆ₐ[ℂ] SeqAlgLimit φ where
  __ := DirectLimit.Algebra.of A (fun _ _ h ↦ seqConnect φ h) n
  map_star' _ := rfl

/-- Stage inclusions commute with the connecting homomorphisms. -/
@[simp]
lemma ofStage_connect {m n : ℕ} (hmn : m ≤ n) (x : A m) :
    ofStage φ n (seqConnect φ hmn x) = ofStage φ m x :=
  DirectLimit.mk_apply (f := fun _ _ h ↦ seqConnect φ h) m n x hmn

/-- Every element of `SeqAlgLimit φ` lifts from a finite stage `A n`. -/
theorem exists_eq_ofStage (w : SeqAlgLimit φ) : ∃ n x, w = ofStage φ n x :=
  DirectLimit.exists_eq_mk _ w

/-- Seminormed additive commutative group structure on `SeqAlgLimit φ`. -/
instance instSeminormedAddCommGroup : SeminormedAddCommGroup (SeqAlgLimit φ) :=
  @AddGroupSeminorm.toSeminormedAddCommGroup (SeqAlgLimit φ) _
    { toFun := DirectLimit.lift (fun _ _ h ↦ seqConnect φ h) (fun _ ↦ seqStageSeminorm φ)
        fun _ _ h x ↦ (seqStageSeminorm_connect φ h x).symm
      map_zero' := by
        rw [DirectLimit.zero_def (f := fun _ _ h ↦ seqConnect φ h) 0, DirectLimit.lift_def]
        exact seqStageSeminorm_zero φ 0
      add_le' := DirectLimit.induction₂ _ fun n a b ↦ by
        rw [DirectLimit.add_def, DirectLimit.lift_def, DirectLimit.lift_def, DirectLimit.lift_def]
        exact le_of_tendsto_of_tendsto (tendsto_stageNormSeq φ (a + b))
          ((tendsto_stageNormSeq φ a).add (tendsto_stageNormSeq φ b)) <|
          eventually_atTop.mpr ⟨n, fun _ h ↦ by simp [h, norm_add_le]⟩
      neg' := DirectLimit.induction _ fun n a ↦ by
        rw [DirectLimit.neg_def, DirectLimit.lift_def, DirectLimit.lift_def]
        exact tendsto_nhds_unique (tendsto_stageNormSeq φ (-a)) <|
          (tendsto_stageNormSeq φ a).congr' <| eventually_atTop.mpr ⟨n, fun _ h ↦ by simp [h]⟩ }

/-- The seminorm of a stage element in `SeqAlgLimit φ` equals its asymptotic seminorm. -/
@[simp]
lemma norm_ofStage (n : ℕ) (x : A n) : ‖ofStage φ n x‖ = seqStageSeminorm φ x := by rfl

/-- Seminormed ring structure on `SeqAlgLimit φ`. -/
instance instSeminormedRing : SeminormedRing (SeqAlgLimit φ) where
  __ : SeminormedAddCommGroup (SeqAlgLimit φ) := inferInstance
  __ : Ring (SeqAlgLimit φ) := inferInstance
  norm_mul_le := DirectLimit.induction₂ _ fun n a b ↦ by
    rw [DirectLimit.mul_def]
    change seqStageSeminorm φ (a * b) ≤ seqStageSeminorm φ a * seqStageSeminorm φ b
    exact le_of_tendsto_of_tendsto (tendsto_stageNormSeq φ (a * b))
      ((tendsto_stageNormSeq φ a).mul (tendsto_stageNormSeq φ b)) <|
      eventually_atTop.mpr ⟨n, fun _ h ↦ by simp [h, norm_mul_le]⟩

/-- Complex normed space structure on `SeqAlgLimit φ`. -/
instance instNormedSpace : NormedSpace ℂ (SeqAlgLimit φ) where
  __ : Module ℂ (SeqAlgLimit φ) := inferInstance
  norm_smul_le c := DirectLimit.induction _ fun n a ↦ by
    rw [DirectLimit.smul_def]
    change seqStageSeminorm φ (c • a) ≤ ‖c‖ * seqStageSeminorm φ a
    exact (tendsto_nhds_unique (tendsto_stageNormSeq φ (c • a)) <|
      ((tendsto_stageNormSeq φ a).const_mul ‖c‖).congr' <|
        eventually_atTop.mpr ⟨n, fun _ h ↦ by simp [h, norm_smul]⟩).le

/-- Uniform continuity of scalar multiplication by constants on `SeqAlgLimit φ`. -/
instance instUniformContinuousConstSMul : UniformContinuousConstSMul ℂ (SeqAlgLimit φ) where
  uniformContinuous_const_smul c := (LipschitzWith.of_dist_le_mul (K := ‖c‖₊) fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub]
    exact norm_smul_le c (x - y)).uniformContinuous

/-- Isometric star operation on `SeqAlgLimit φ`. -/
instance instNormedStarGroup : NormedStarGroup (SeqAlgLimit φ) where
  norm_star_le := DirectLimit.induction _ fun n a ↦ by
    rw [DirectLimit.star_def]
    change seqStageSeminorm φ (star a) ≤ seqStageSeminorm φ a
    exact (tendsto_nhds_unique (tendsto_stageNormSeq φ (star a)) <|
      (tendsto_stageNormSeq φ a).congr' <|
        eventually_atTop.mpr ⟨n, fun _ h ↦ by simp [h, map_star]⟩).le

/-- The asymptotic seminorm on `SeqAlgLimit φ` satisfies the $C^*$-identity. -/
lemma norm_star_mul_self (x : SeqAlgLimit φ) : ‖star x * x‖ = ‖x‖ * ‖x‖ := by
  induction x using DirectLimit.induction with
  | ih n a =>
    rw [DirectLimit.star_def, DirectLimit.mul_def]
    change seqStageSeminorm φ (star a * a) = seqStageSeminorm φ a * seqStageSeminorm φ a
    exact tendsto_nhds_unique (tendsto_stageNormSeq φ (star a * a)) <|
      ((tendsto_stageNormSeq φ a).mul (tendsto_stageNormSeq φ a)).congr' <|
        eventually_atTop.mpr ⟨n, fun _ h ↦ by
          simp only [h, ↓reduceDIte, map_mul, map_star, CStarRing.norm_star_mul_self]⟩

/-- Algebraic direct-limit descent of a compatible family of unital $*$-homomorphisms into a
unital $C^*$-algebra `B`. -/
def lift {B : Type*} [CStarAlgebra B] (ψ : ∀ n, A n →⋆ₐ[ℂ] B)
    (hψ : ∀ ⦃m n : ℕ⦄ (hmn : m ≤ n) (x : A m), ψ n (seqConnect φ hmn x) = ψ m x) :
    SeqAlgLimit φ →⋆ₐ[ℂ] B where
  __ := DirectLimit.Algebra.lift A (fun _ _ h ↦ seqConnect φ h) B
    (fun n ↦ (ψ n).toAlgHom) (fun _ _ h x ↦ hψ h x)
  map_star' := DirectLimit.lift_star (f := fun _ _ h ↦ seqConnect φ h) ψ
    fun _ _ h x ↦ (hψ h x).symm

/-- Evaluation of `SeqAlgLimit.lift` on a stage inclusion recovers `ψ n`. -/
@[simp]
lemma lift_ofStage {B : Type*} [CStarAlgebra B] (ψ : ∀ n, A n →⋆ₐ[ℂ] B)
    (hψ : ∀ ⦃m n : ℕ⦄ (hmn : m ≤ n) (x : A m), ψ n (seqConnect φ hmn x) = ψ m x)
    (n : ℕ) (x : A n) : lift φ ψ hψ (ofStage φ n x) = ψ n x := by rfl

end SeqAlgLimit
end AlgebraicLimit

/-! ### Section 3: Completed $C^*$-Algebra Inductive Limit and Universal Property -/

section CompletedLimit

variable {A : ℕ → Type u} [∀ n, CStarAlgebra (A n)] (φ : ∀ n, A n →⋆ₐ[ℂ] A (n + 1))

/-- The sequential inductive limit $\varinjlim (A_n, \varphi_n)$ of unital complex
$C^*$-algebras, constructed as the separated $C^*$-completion of `SeqAlgLimit φ`. -/
abbrev SeqInductiveLimit (φ : ∀ n, A n →⋆ₐ[ℂ] A (n + 1)) : Type u :=
  UniformSpace.Completion (SeqAlgLimit φ)

/-- Normed complex algebra structure on `SeqInductiveLimit φ`. -/
instance instNormedAlgebraSeqInductiveLimit : NormedAlgebra ℂ (SeqInductiveLimit φ) where
  __ : Algebra ℂ (SeqInductiveLimit φ) := inferInstance
  norm_smul_le := norm_smul_le

/-- $C^*$-ring structure on `SeqInductiveLimit φ`. -/
instance instCStarRingSeqInductiveLimit : CStarRing (SeqInductiveLimit φ) :=
  Completion.cstarRing fun x ↦ (SeqAlgLimit.norm_star_mul_self φ x).ge

/-- Unital complex $C^*$-algebra structure on `SeqInductiveLimit φ`. -/
instance instCStarAlgebraSeqInductiveLimit : CStarAlgebra (SeqInductiveLimit φ) where

private lemma completion_ext_un {Y : Type*} [UniformSpace Y] [T2Space Y] [CompleteSpace Y]
    {f : SeqAlgLimit φ → Y} (hf : UniformContinuous f)
    {op₁ : SeqInductiveLimit φ → SeqInductiveLimit φ} {op₂ : Y → Y}
    (h1 : Continuous op₁) (h2 : Continuous op₂)
    (hfg : ∀ u : SeqAlgLimit φ, Completion.extension f (op₁ u) = op₂ (f u))
    (x : SeqInductiveLimit φ) :
    Completion.extension f (op₁ x) = op₂ (Completion.extension f x) := by
  induction x using Completion.induction_on with
  | hp =>
    exact isClosed_eq (Completion.continuous_extension.comp h1)
      (h2.comp Completion.continuous_extension)
  | ih u => rw [hfg u, Completion.extension_coe hf]

private lemma completion_ext_bin {Y : Type*} [UniformSpace Y] [T2Space Y] [CompleteSpace Y]
    {f : SeqAlgLimit φ → Y} (hf : UniformContinuous f)
    {op₁ : SeqInductiveLimit φ → SeqInductiveLimit φ → SeqInductiveLimit φ} {op₂ : Y → Y → Y}
    (h1 : Continuous fun p : SeqInductiveLimit φ × SeqInductiveLimit φ ↦ op₁ p.1 p.2)
    (h2 : Continuous fun p : Y × Y ↦ op₂ p.1 p.2)
    (hfg : ∀ u v : SeqAlgLimit φ, Completion.extension f (op₁ u v) = op₂ (f u) (f v))
    (x y : SeqInductiveLimit φ) :
    Completion.extension f (op₁ x y) =
      op₂ (Completion.extension f x) (Completion.extension f y) := by
  induction x, y using Completion.induction_on₂ with
  | hp =>
    exact isClosed_eq (Completion.continuous_extension.comp h1)
      (h2.comp ((Completion.continuous_extension.comp continuous_fst).prodMk
        (Completion.continuous_extension.comp continuous_snd)))
  | ih u v => rw [hfg u v, Completion.extension_coe hf, Completion.extension_coe hf]

namespace SeqInductiveLimit

/-- Canonical stage-$n$ unital $*$-homomorphism `A n →⋆ₐ[ℂ] SeqInductiveLimit φ`. -/
def embed (n : ℕ) : A n →⋆ₐ[ℂ] SeqInductiveLimit φ where
  toFun x := (SeqAlgLimit.ofStage φ n x : SeqInductiveLimit φ)
  map_one' := by rw [map_one]; exact Completion.coe_one (α := SeqAlgLimit φ)
  map_mul' _ _ := by rw [map_mul]; exact Completion.coe_mul _ _
  map_zero' := by rw [map_zero]; exact Completion.coe_zero (α := SeqAlgLimit φ)
  map_add' _ _ := by rw [map_add]; exact Completion.coe_add _ _
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, map_one,
      Completion.coe_smul, Completion.coe_one (α := SeqAlgLimit φ)]
  map_star' _ := by rw [map_star]; exact Completion.coe_star _

/-- Definitional unfolding of `CStarAlgebra.SeqInductiveLimit.embed`. -/
lemma embed_def (n : ℕ) (x : A n) :
    embed φ n x = (SeqAlgLimit.ofStage φ n x : SeqInductiveLimit φ) := by rfl

/-- Stage embeddings commute with the connecting homomorphisms `seqConnect φ`. -/
@[simp, grind =]
lemma embed_seqConnect {m n : ℕ} (hmn : m ≤ n) (x : A m) :
    embed φ n (seqConnect φ hmn x) = embed φ m x :=
  congrArg ((↑) : SeqAlgLimit φ → SeqInductiveLimit φ) (SeqAlgLimit.ofStage_connect φ hmn x)

/-- Norm formula for a stage element inside `SeqInductiveLimit φ`. -/
lemma norm_embed (n : ℕ) (x : A n) :
    ‖embed φ n x‖ = ⨅ k : {k : ℕ // n ≤ k}, ‖seqConnect φ k.property x‖ :=
  Completion.norm_coe (SeqAlgLimit.ofStage φ n x)

/-- Norm of `embed φ n x` expressed via `seqStageSeminorm`. -/
lemma norm_embed_eq_seqStageSeminorm (n : ℕ) (x : A n) :
    ‖embed φ n x‖ = seqStageSeminorm φ x :=
  (norm_embed φ n x).trans (seqStageSeminorm_def φ x).symm

/-- Every stage embedding `embed φ n` is contractive. -/
lemma norm_embed_le (n : ℕ) (x : A n) : ‖embed φ n x‖ ≤ ‖x‖ :=
  (norm_embed_eq_seqStageSeminorm φ n x).le.trans (seqStageSeminorm_le_norm φ x)

/-- If every connecting map `φ k` is injective, then every stage embedding `embed φ n` is an
isometry. -/
theorem isometry_embed {φ : ∀ n, A n →⋆ₐ[ℂ] A (n + 1)}
    (hφ : ∀ k, Function.Injective (φ k)) (n : ℕ) : Isometry (embed φ n) := by
  refine AddMonoidHomClass.isometry_of_norm (embed φ n) fun x ↦ ?_
  rw [norm_embed_eq_seqStageSeminorm, seqStageSeminorm_eq_norm_of_injective hφ]

/-- If every connecting map `φ k` is injective, then every stage embedding `embed φ n` is
injective. -/
theorem injective_embed {φ : ∀ n, A n →⋆ₐ[ℂ] A (n + 1)}
    (hφ : ∀ k, Function.Injective (φ k)) (n : ℕ) : Function.Injective (embed φ n) :=
  (isometry_embed hφ n).injective

/-- The union of the stage images `⋃ n, Set.range (embed φ n)` is norm-dense in
`SeqInductiveLimit φ`. -/
theorem dense_iUnion_range_embed : Dense (⋃ n : ℕ, Set.range (embed φ n)) := by
  rw [show (⋃ n : ℕ, Set.range (embed φ n)) =
      Set.range ((↑) : SeqAlgLimit φ → SeqInductiveLimit φ) from Set.ext fun _ ↦ by
    simp only [Set.mem_iUnion, Set.mem_range]
    exact ⟨fun ⟨n, x, hx⟩ ↦ ⟨SeqAlgLimit.ofStage φ n x, hx⟩,
      fun ⟨w, hw⟩ ↦ by obtain ⟨n, x, rfl⟩ := SeqAlgLimit.exists_eq_ofStage φ w; exact ⟨n, x, hw⟩⟩]
  exact Completion.denseRange_coe

/-- `(A, seqConnect φ, SeqInductiveLimit φ, embed φ)` is a canonical $C^*$-inductive limit
cocone in the sense of `PaperLib.CStarAlgebra.IsInductiveLimitCocone`. -/
theorem isInductiveLimitCocone :
    PaperLib.CStarAlgebra.IsInductiveLimitCocone
      (fun _ _ h ↦ (seqConnect φ h).toNonUnitalStarAlgHom)
      (fun n ↦ (embed φ n).toNonUnitalStarAlgHom) :=
  ⟨fun _ _ h a ↦ embed_seqConnect φ h a,
   fun n a ↦ norm_embed φ n a, dense_iUnion_range_embed φ⟩

/-- Unital $*$-homomorphisms out of `SeqInductiveLimit φ` are uniquely determined on stage
embeddings. -/
theorem hom_ext {φ : ∀ n, A n →⋆ₐ[ℂ] A (n + 1)} {B : Type*} [CStarAlgebra B]
    {ψ₁ ψ₂ : SeqInductiveLimit φ →⋆ₐ[ℂ] B}
    (h : ∀ (n : ℕ) (x : A n), ψ₁ (embed φ n x) = ψ₂ (embed φ n x)) : ψ₁ = ψ₂ :=
  StarAlgHom.ext fun z ↦ by
    induction z using Completion.induction_on with
    | hp => exact isClosed_eq (map_continuous ψ₁) (map_continuous ψ₂)
    | ih w => obtain ⟨n, x, rfl⟩ := SeqAlgLimit.exists_eq_ofStage φ w; exact h n x

/-- Non-unital $*$-homomorphisms out of `SeqInductiveLimit φ` are uniquely determined on stage
embeddings. -/
theorem nonUnitalHom_ext {φ : ∀ n, A n →⋆ₐ[ℂ] A (n + 1)} {B : Type*}
    [NonUnitalCStarAlgebra B] {ψ₁ ψ₂ : SeqInductiveLimit φ →⋆ₙₐ[ℂ] B}
    (h : ∀ (n : ℕ) (x : A n), ψ₁ (embed φ n x) = ψ₂ (embed φ n x)) : ψ₁ = ψ₂ :=
  NonUnitalStarAlgHom.ext fun z ↦ by
    induction z using Completion.induction_on with
    | hp => exact isClosed_eq (map_continuous ψ₁) (map_continuous ψ₂)
    | ih w => obtain ⟨n, x, rfl⟩ := SeqAlgLimit.exists_eq_ofStage φ w; exact h n x

/-- One-step compatibility `ψ (n + 1) (φ n x) = ψ n x` implies full connecting-map compatibility
`ψ n (seqConnect φ hmn x) = ψ m x` for all `m ≤ n`. -/
lemma compat_of_succ {B : Type*} [CStarAlgebra B] (ψ : ∀ n, A n →⋆ₐ[ℂ] B)
    (hstep : ∀ (n : ℕ) (x : A n), ψ (n + 1) (φ n x) = ψ n x) :
    ∀ ⦃m n : ℕ⦄ (hmn : m ≤ n) (x : A m), ψ n (seqConnect φ hmn x) = ψ m x := by
  intro m n hmn x
  induction n with
  | zero =>
    obtain rfl := Nat.le_zero.mp hmn
    simp [seqConnect_refl]
  | succ n ih =>
    by_cases h : m = n + 1
    · subst h
      simp [seqConnect_refl]
    · have hle : m ≤ n := Nat.le_of_lt_succ (lt_of_le_of_ne hmn h)
      rw [← seqConnect_apply_seqConnect φ hle (Nat.le_succ n), seqConnect_succ, hstep, ih hle]

section UniversalProperty

variable {B : Type*} [CStarAlgebra B] (ψ : ∀ n, A n →⋆ₐ[ℂ] B)
  (hψ : ∀ ⦃m n : ℕ⦄ (hmn : m ≤ n) (x : A m), ψ n (seqConnect φ hmn x) = ψ m x)

private lemma lipschitzWith_algLift : LipschitzWith 1 (SeqAlgLimit.lift φ ψ hψ) := by
  refine LipschitzWith.of_dist_le_mul <| DirectLimit.induction₂ _ fun m a b ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub, DirectLimit.sub_def]
  change ‖ψ m (a - b)‖ ≤ seqStageSeminorm φ (a - b)
  rw [seqStageSeminorm_def]
  have : Nonempty {k : ℕ // m ≤ k} := ⟨⟨m, le_rfl⟩⟩
  refine le_ciInf fun k ↦ ?_
  rw [← hψ k.property (a - b)]
  exact NonUnitalStarAlgHom.norm_apply_le (ψ k.val).toNonUnitalStarAlgHom _

/-- **Universal property of `SeqInductiveLimit φ`**: any compatible family of unital
$*$-homomorphisms `ψ n : A n →⋆ₐ[ℂ] B` into a unital $C^*$-algebra `B` extends uniquely to a
unital $*$-homomorphism `SeqInductiveLimit φ →⋆ₐ[ℂ] B`. -/
def lift : SeqInductiveLimit φ →⋆ₐ[ℂ] B :=
  { toFun := Completion.extension (SeqAlgLimit.lift φ ψ hψ)
    map_one' := by
      have huc := (lipschitzWith_algLift φ ψ hψ).uniformContinuous
      rw [← Completion.coe_one (α := SeqAlgLimit φ), Completion.extension_coe huc, map_one]
    map_zero' := by
      have huc := (lipschitzWith_algLift φ ψ hψ).uniformContinuous
      rw [← Completion.coe_zero (α := SeqAlgLimit φ), Completion.extension_coe huc, map_zero]
    map_add' x y := by
      have huc := (lipschitzWith_algLift φ ψ hψ).uniformContinuous
      exact completion_ext_bin φ huc continuous_add continuous_add
        (fun _ _ ↦ by rw [← Completion.coe_add, Completion.extension_coe huc, map_add]) x y
    map_mul' x y := by
      have huc := (lipschitzWith_algLift φ ψ hψ).uniformContinuous
      exact completion_ext_bin φ huc continuous_mul continuous_mul
        (fun _ _ ↦ by rw [← Completion.coe_mul, Completion.extension_coe huc, map_mul]) x y
    commutes' c := by
      have huc := (lipschitzWith_algLift φ ψ hψ).uniformContinuous
      rw [Algebra.algebraMap_eq_smul_one, ← Completion.coe_one (α := SeqAlgLimit φ),
        ← Completion.coe_smul, Completion.extension_coe huc, map_smul, map_one,
        Algebra.algebraMap_eq_smul_one]
    map_star' x := by
      have huc := (lipschitzWith_algLift φ ψ hψ).uniformContinuous
      exact completion_ext_un φ huc continuous_star continuous_star
        (fun _ ↦ by rw [← Completion.coe_star, Completion.extension_coe huc, map_star]) x }

/-- Evaluation of `SeqInductiveLimit.lift` on a stage embedding recovers `ψ n`. -/
@[simp, grind =]
lemma lift_embed (n : ℕ) (x : A n) : lift φ ψ hψ (embed φ n x) = ψ n x :=
  Completion.extension_coe (lipschitzWith_algLift φ ψ hψ).uniformContinuous
    (SeqAlgLimit.ofStage φ n x)

/-- Composition of `SeqInductiveLimit.lift` with `embed φ n` equals `ψ n`. -/
lemma lift_comp_embed (n : ℕ) : (lift φ ψ hψ).comp (embed φ n) = ψ n :=
  StarAlgHom.ext fun x ↦ lift_embed φ ψ hψ n x

include hψ in
/-- Existence and uniqueness of the universal extension `SeqInductiveLimit φ →⋆ₐ[ℂ] B`. -/
theorem existsUnique_lift :
    ∃! Ψ : SeqInductiveLimit φ →⋆ₐ[ℂ] B, ∀ n : ℕ, Ψ.comp (embed φ n) = ψ n :=
  ⟨lift φ ψ hψ, lift_comp_embed φ ψ hψ, fun Ψ hΨ ↦
    hom_ext fun n x ↦ by rw [lift_embed, ← hΨ n]; rfl⟩

end UniversalProperty

/-! ### Section 4: Closed Two-Sided Ideals and Nontriviality -/

/-- **Ideal lifting in injective sequential $C^*$-inductive limits**: if every connecting
homomorphism `φ k` is injective and `I` is a nonzero closed two-sided ideal of
`SeqInductiveLimit φ`, then `I` meets the image of some stage `A n` nontrivially. -/
theorem exists_comap_ne_bot_of_isClosed {φ : ∀ n, A n →⋆ₐ[ℂ] A (n + 1)}
    (hφ : ∀ k, Function.Injective (φ k)) {I : TwoSidedIdeal (SeqInductiveLimit φ)}
    (hI : IsClosed (I : Set (SeqInductiveLimit φ))) (hne : I ≠ ⊥) :
    ∃ n : ℕ, ∃ x : A n, x ≠ 0 ∧ embed φ n x ∈ I := by
  by_contra hnot
  push Not at hnot
  have : IsClosed (I : Set (SeqInductiveLimit φ)) := hI
  let q := TwoSidedIdeal.Quotient.mkStarAlgHom I
  have hq_cont : Continuous q :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
      exact NonUnitalStarAlgHom.norm_apply_le q (x - y)).continuous
  have hnorm_stage : ∀ (n : ℕ) (x : A n), ‖q (embed φ n x)‖ = ‖embed φ n x‖ := by
    intro n x
    let fn : A n →⋆ₙₐ[ℂ] (SeqInductiveLimit φ ⧸ I) :=
      q.comp (embed φ n).toNonUnitalStarAlgHom
    have hfn_inj : Function.Injective fn := fun y z hyz ↦ by
      have hsub : TwoSidedIdeal.Quotient.mk I (embed φ n (y - z)) = 0 := by
        have h0 : fn (y - z) = 0 := by rw [map_sub, hyz, sub_self]
        rw [← TwoSidedIdeal.Quotient.mkStarAlgHom_apply I]
        exact h0
      have hmem : embed φ n (y - z) ∈ I := TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp hsub
      have hsub0 : y - z = 0 := by
        by_contra hne'
        exact hnot n (y - z) hne' hmem
      exact sub_eq_zero.mp hsub0
    have hiso : Isometry fn := NonUnitalStarAlgHom.isometry fn hfn_inj
    have hq_norm : ‖fn x‖ = ‖x‖ := hiso.norm_map_of_map_zero (map_zero fn) x
    have he_norm : ‖embed φ n x‖ = ‖x‖ :=
      (isometry_embed hφ n).norm_map_of_map_zero (map_zero (embed φ n)) x
    exact hq_norm.trans he_norm.symm
  have hnorm_all : ∀ a : SeqInductiveLimit φ, ‖q a‖ = ‖a‖ := fun a ↦ by
    have hcl : IsClosed {z : SeqInductiveLimit φ | ‖q z‖ = ‖z‖} :=
      isClosed_eq hq_cont.norm continuous_norm
    have hsub : (⋃ n : ℕ, Set.range (embed φ n)) ⊆
        {z : SeqInductiveLimit φ | ‖q z‖ = ‖z‖} := by
      rintro _ ⟨_, ⟨n, rfl⟩, x, rfl⟩
      exact hnorm_stage n x
    have huniv : {z : SeqInductiveLimit φ | ‖q z‖ = ‖z‖} = Set.univ :=
      Set.eq_univ_of_subset (closure_minimal hsub hcl) (dense_iUnion_range_embed φ).closure_eq
    have ha : a ∈ {z : SeqInductiveLimit φ | ‖q z‖ = ‖z‖} := huniv.symm ▸ trivial
    exact ha
  apply hne
  refine le_antisymm (fun a ha ↦ ?_) bot_le
  have hqa : q a = 0 := by
    rw [show q a = TwoSidedIdeal.Quotient.mk I a from TwoSidedIdeal.Quotient.mkStarAlgHom_apply I a]
    exact TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr ha
  have hna : ‖a‖ = 0 := by rw [← hnorm_all a, hqa, norm_zero]
  rw [TwoSidedIdeal.mem_bot]
  exact norm_eq_zero.mp hna

/-- If every connecting homomorphism `φ k` is injective and `A 0` is nontrivial, then
`SeqInductiveLimit φ` is nontrivial. -/
theorem nontrivial_of_injective {φ : ∀ n, A n →⋆ₐ[ℂ] A (n + 1)}
    (hφ : ∀ k, Function.Injective (φ k)) [Nontrivial (A 0)] :
    Nontrivial (SeqInductiveLimit φ) :=
  (injective_embed hφ 0).nontrivial

end SeqInductiveLimit

end CompletedLimit

/-! ### Section 5: Concrete Witness on the Constant Complex System -/

section ConcreteWitness

/-- Non-degenerate concrete witness: the sequential inductive limit of the constant system
`n ↦ ℂ` with identity connecting maps `StarAlgHom.id ℂ ℂ` is nontrivial, preserves `1` at stage
`0`, and embeds every stage `ℂ` isometrically. -/
theorem seqInductiveLimit_constComplex_witness :
    Nontrivial (SeqInductiveLimit (fun _ : ℕ ↦ StarAlgHom.id ℂ ℂ)) ∧
      SeqInductiveLimit.embed (fun _ : ℕ ↦ StarAlgHom.id ℂ ℂ) 0 (1 : ℂ) = 1 ∧
      ∀ (n : ℕ) (z : ℂ),
        ‖SeqInductiveLimit.embed (fun _ : ℕ ↦ StarAlgHom.id ℂ ℂ) n z‖ = ‖z‖ := by
  have hφ : ∀ k : ℕ, Function.Injective (StarAlgHom.id ℂ ℂ) := fun _ _ _ h ↦ h
  refine ⟨SeqInductiveLimit.nontrivial_of_injective hφ, map_one _, fun n z ↦ ?_⟩
  exact (SeqInductiveLimit.isometry_embed hφ n).norm_map_of_map_zero (map_zero _) z

/-- The sequential inductive limit of the constant complex system `ℂ → ℂ → ⋯` is nontrivial. -/
theorem nontrivial_seqInductiveLimit_constComplex :
    Nontrivial (SeqInductiveLimit (fun _ : ℕ ↦ StarAlgHom.id ℂ ℂ)) :=
  seqInductiveLimit_constComplex_witness.1

/-- Stage-`0` embedding into the constant complex sequential inductive limit preserves `1`. -/
theorem seqInductiveLimit_constComplex_embed_one :
    SeqInductiveLimit.embed (fun _ : ℕ ↦ StarAlgHom.id ℂ ℂ) 0 (1 : ℂ) = 1 :=
  seqInductiveLimit_constComplex_witness.2.1

end ConcreteWitness

end CStarAlgebra

end
