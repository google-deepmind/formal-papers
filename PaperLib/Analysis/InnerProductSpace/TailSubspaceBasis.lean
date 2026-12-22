module

public import PaperLib.Analysis.InnerProductSpace.SemiFrame

/-!
# Decreasing Tail Subspaces and Interleaved Orthonormal Decomposition

For a total sequence `(v_n)_{n ≥ 1}` in a Hilbert space `H` over `𝕜` (`[RCLike 𝕜]`), constructs the
decreasing closed tail subspaces `H_n = \overline{\mathrm{span}}\{v_k : k ≥ n\}` and their limit
`H_∞ = \bigcap_{n ≥ 1} H_n`, proves `dim(H_n ∩ H_{n+1}ᗮ) ≤ 1`, extracts orthonormal (zero-padded)
sequences `(x_n)` for `H_∞ᗮ` and `(y_n)` for `H_∞`, and interleaves them as `u_{2n-1} = x_n`,
`u_{2n} = y_n` with `u_n ∈ H_{\lceil n/2 \rceil}` and `z = \sum_{n=1}^∞ ⟪u_n, z⟫ u_n` in `H`.

## Main declarations

- `IsTotalFamily.separableSpace`
- `tailSpan`, `tailSpan_def`, `tailInfty`, `tailInfty_def`, `mem_tailInfty_iff`,
  `isClosed_tailSpan`, `isClosed_tailInfty`, `completeSpace_tailSpan`, `completeSpace_tailInfty`,
  `tailSpan_one_eq_top`, `tailSpan_antitone`, `tailSpan_succ_le`, `tailInfty_le_tailSpan`,
  `mem_tailSpan_of_ge`, `mem_tailSpan_self`, `span_le_tailSpan`
- `tailSpan_inf_orthogonal_succ_le_span`, `finiteDimensional_tailSpan_inf_orthogonal_succ`,
  `rank_tailSpan_inf_orthogonal_succ_le_one`, `finrank_tailSpan_inf_orthogonal_succ_le_one`,
  `exists_norm_one_mem_tailSpan_inf_orthogonal_succ`, `stepOrthoVec`, `stepOrthoVec_mem_tailSpan`,
  `stepOrthoVec_mem_orthogonal_succ`, `stepOrthoVec_mem_orthogonal_tailInfty`,
  `norm_stepOrthoVec_eq_zero_or_one`, `inner_stepOrthoVec_eq_zero`,
  `mem_tailSpan_of_forall_inner_stepOrthoVec_eq_zero`,
  `eq_zero_of_mem_orthogonal_tailInfty_of_forall_inner_stepOrthoVec_eq_zero`
- `exists_countable_orthonormal_seq_of_separable`, `tailInftyOrthoSeq`,
  `tailInftyOrthoSeq_mem_tailInfty`, `norm_tailInftyOrthoSeq_eq_zero_or_one`,
  `inner_tailInftyOrthoSeq_eq_zero`,
  `eq_zero_of_mem_tailInfty_of_forall_inner_tailInftyOrthoSeq_eq_zero`
- `interleavedOrthoSeq`, `interleavedOrthoSeq_two_mul_sub_one`, `interleavedOrthoSeq_two_mul`,
  `interleavedOrthoSeq_mem_tailSpan`, `norm_interleavedOrthoSeq_eq_zero_or_one`,
  `norm_interleavedOrthoSeq_le_one`, `inner_interleavedOrthoSeq_eq_zero`,
  `eq_zero_of_forall_inner_interleavedOrthoSeq_eq_zero`, `hasSum_inner_smul_interleavedOrthoSeq`
- `nontrivialTailInftySeq`, `nontrivialTailInftySeq_two_mul`,
  `nontrivialTailInftySeq_of_not_even`, `nontrivialTailInftySeq_two_mul_sub_one`,
  `isTotalFamily_nontrivialTailInftySeq`, `nontrivial_tailInfty_nontrivialTailInftySeq`,
  `nontrivial_orthogonal_tailInfty_nontrivialTailInftySeq`

## References

* Narutaka Ozawa, *Total sequences and the lower frame inequality*, arXiv:2507.04899 (2025)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace

namespace InnerProductSpace

/-! ### Separability from a countable total family -/

section Separability

private lemma separableSpace_of_rclike (𝕜 : Type*) [RCLike 𝕜] :
    TopologicalSpace.SeparableSpace 𝕜 := by
  refine ⟨⟨Set.range fun q : ℚ × ℚ ↦ (q.1 : 𝕜) + (q.2 : 𝕜) * RCLike.I,
    Set.countable_range _, dense_iff_closure_eq.mpr (Set.eq_univ_iff_forall.mpr fun z ↦
      Metric.mem_closure_iff.mpr fun ε hε ↦ ?_)⟩⟩
  obtain ⟨q₁, hq₁⟩ := exists_rat_btwn (show RCLike.re z - ε / 2 < RCLike.re z by linarith)
  obtain ⟨q₂, hq₂⟩ := exists_rat_btwn (show RCLike.im z - ε / 2 < RCLike.im z by linarith)
  refine ⟨(q₁ : 𝕜) + (q₂ : 𝕜) * RCLike.I, Set.mem_range_self (q₁, q₂), ?_⟩
  have hre : ‖((RCLike.re z - q₁ : ℝ) : 𝕜)‖ < ε / 2 := by
    rw [RCLike.norm_ofReal, abs_of_pos (by linarith)]; linarith
  have him : ‖((RCLike.im z - q₂ : ℝ) : 𝕜) * RCLike.I‖ < ε / 2 := by
    rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (by linarith), RCLike.norm_I]
    split_ifs <;> nlinarith
  have hdiff : ((RCLike.re z : 𝕜) + (RCLike.im z : 𝕜) * RCLike.I) -
      ((q₁ : 𝕜) + (q₂ : 𝕜) * RCLike.I) =
      ((RCLike.re z - q₁ : ℝ) : 𝕜) + ((RCLike.im z - q₂ : ℝ) : 𝕜) * RCLike.I := by
    push_cast; ring
  rw [dist_eq_norm, ← RCLike.re_add_im z, hdiff]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- Any inner product space over `𝕜` (`[RCLike 𝕜]`) admitting a countable total family is
separable. -/
theorem IsTotalFamily.separableSpace {ι 𝕜 H : Type*} [Countable ι] [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {v : ι → H} (hv : IsTotalFamily 𝕜 v) :
    TopologicalSpace.SeparableSpace H := by
  have : TopologicalSpace.SeparableSpace 𝕜 := separableSpace_of_rclike 𝕜
  rw [← TopologicalSpace.isSeparable_univ_iff, ← (isTotalFamily_iff.mp hv).closure_eq]
  exact (Set.countable_range v).isSeparable.span.closure

end Separability

/-! ### Decreasing tail subspaces `H_n` and `H_∞` -/

section TailSubspaces

variable (𝕜 : Type*) {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The closed `𝕜`-linear span `H_n = \overline{\mathrm{span}}\{v_k : k ≥ n\}` of the `n`-th
tail of `v : ℕ+ → H`. -/
@[expose] def tailSpan (v : ℕ+ → H) (n : ℕ+) : Submodule 𝕜 H :=
  (Submodule.span 𝕜 (v '' {k : ℕ+ | (n : ℕ) ≤ (k : ℕ)})).topologicalClosure

/-- Definitional equation for `InnerProductSpace.tailSpan`. -/
theorem tailSpan_def (v : ℕ+ → H) (n : ℕ+) :
    tailSpan 𝕜 v n =
      (Submodule.span 𝕜 (v '' {k : ℕ+ | (n : ℕ) ≤ (k : ℕ)})).topologicalClosure := rfl

/-- The intersection `H_∞ = ⋂_{n ≥ 1} H_n` of all tail spans of `v`. -/
@[expose] def tailInfty (v : ℕ+ → H) : Submodule 𝕜 H := ⨅ n : ℕ+, tailSpan 𝕜 v n

/-- Definitional equation for `InnerProductSpace.tailInfty`. -/
theorem tailInfty_def (v : ℕ+ → H) : tailInfty 𝕜 v = ⨅ n : ℕ+, tailSpan 𝕜 v n := rfl

variable {𝕜}

/-- Membership characterization for `InnerProductSpace.tailInfty`. -/
theorem mem_tailInfty_iff {v : ℕ+ → H} {x : H} :
    x ∈ tailInfty 𝕜 v ↔ ∀ n : ℕ+, x ∈ tailSpan 𝕜 v n :=
  Submodule.mem_iInf _

/-- Each tail subspace `tailSpan 𝕜 v n` is closed in `H`. -/
theorem isClosed_tailSpan (v : ℕ+ → H) (n : ℕ+) : IsClosed (tailSpan 𝕜 v n : Set H) :=
  Submodule.isClosed_topologicalClosure _

/-- The intersection subspace `tailInfty 𝕜 v` is closed in `H`. -/
theorem isClosed_tailInfty (v : ℕ+ → H) : IsClosed (tailInfty 𝕜 v : Set H) :=
  (Submodule.coe_iInf (tailSpan 𝕜 v)).symm ▸ isClosed_iInter fun n ↦ isClosed_tailSpan v n

/-- Every tail subspace of a Hilbert space is complete. -/
instance completeSpace_tailSpan [CompleteSpace H] (v : ℕ+ → H) (n : ℕ+) :
    CompleteSpace (tailSpan 𝕜 v n) := (isClosed_tailSpan v n).completeSpace_coe

/-- The intersection tail subspace `tailInfty 𝕜 v` of a Hilbert space is complete. -/
instance completeSpace_tailInfty [CompleteSpace H] (v : ℕ+ → H) :
    CompleteSpace (tailInfty 𝕜 v) := (isClosed_tailInfty v).completeSpace_coe

/-- For a total sequence `v`, `tailSpan 𝕜 v 1 = ⊤`. -/
theorem tailSpan_one_eq_top {v : ℕ+ → H} (hv : IsTotalFamily 𝕜 v) : tailSpan 𝕜 v 1 = ⊤ := by
  have hset : {k : ℕ+ | ((1 : ℕ+) : ℕ) ≤ (k : ℕ)} = Set.univ :=
    Set.eq_univ_of_forall fun k ↦ k.pos
  rw [tailSpan_def, hset, Set.image_univ]
  exact Submodule.dense_iff_topologicalClosure_eq_top.mp (isTotalFamily_iff.mp hv)

/-- The tail subspaces decrease with `n`: `m ≤ n → tailSpan 𝕜 v n ≤ tailSpan 𝕜 v m`. -/
theorem tailSpan_antitone (v : ℕ+ → H) : Antitone (tailSpan 𝕜 v) :=
  fun _ _ hmn ↦ Submodule.topologicalClosure_mono
    (Submodule.span_mono (Set.image_mono fun _ hk ↦ hmn.trans hk))

/-- `tailSpan 𝕜 v (n + 1) ≤ tailSpan 𝕜 v n`. -/
theorem tailSpan_succ_le (v : ℕ+ → H) (n : ℕ+) : tailSpan 𝕜 v (n + 1) ≤ tailSpan 𝕜 v n :=
  tailSpan_antitone v (Nat.le_succ (n : ℕ))

/-- `tailInfty 𝕜 v ≤ tailSpan 𝕜 v n` for every `n : ℕ+`. -/
theorem tailInfty_le_tailSpan (v : ℕ+ → H) (n : ℕ+) : tailInfty 𝕜 v ≤ tailSpan 𝕜 v n :=
  iInf_le (tailSpan 𝕜 v) n

/-- Every vector `v k` with `n ≤ k` lies in `tailSpan 𝕜 v n`. -/
theorem mem_tailSpan_of_ge (v : ℕ+ → H) {n k : ℕ+} (hnk : n ≤ k) : v k ∈ tailSpan 𝕜 v n :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, hnk, rfl⟩)

/-- `v n ∈ tailSpan 𝕜 v n`. -/
@[simp]
theorem mem_tailSpan_self (v : ℕ+ → H) (n : ℕ+) : v n ∈ tailSpan 𝕜 v n :=
  mem_tailSpan_of_ge v le_rfl

/-- The linear span of the `n`-th tail is contained in `tailSpan 𝕜 v n`. -/
theorem span_le_tailSpan (v : ℕ+ → H) (n : ℕ+) :
    Submodule.span 𝕜 (v '' {k : ℕ+ | (n : ℕ) ≤ (k : ℕ)}) ≤ tailSpan 𝕜 v n :=
  Submodule.le_topologicalClosure _

end TailSubspaces

/-! ### One-dimensional step subspaces `H_n ∩ H_{n+1}ᗮ` and `(x_n)` -/

section StepOrthoVec

/-- `H_n ∩ H_{n+1}ᗮ` lies inside the 1-dimensional span of `P_{H_{n+1}ᗮ}(v_n)`. -/
theorem tailSpan_inf_orthogonal_succ_le_span {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (v : ℕ+ → H) (n : ℕ+) :
    tailSpan 𝕜 v n ⊓ (tailSpan 𝕜 v (n + 1))ᗮ ≤
      Submodule.span 𝕜 {(tailSpan 𝕜 v (n + 1))ᗮ.starProjection (v n)} := by
  let M : Submodule 𝕜 H := tailSpan 𝕜 v (n + 1)
  let P : H →L[𝕜] H := Mᗮ.starProjection
  let L : Submodule 𝕜 H := Submodule.span 𝕜 {P (v n)}
  have hspan_le : Submodule.span 𝕜 (v '' {k : ℕ+ | (n : ℕ) ≤ (k : ℕ)}) ≤
      L.comap P.toLinearMap := by
    rw [Submodule.span_le]; rintro _ ⟨k, hk, rfl⟩; change P (v k) ∈ L
    rcases Nat.eq_or_lt_of_le hk with hkn | hkn
    · exact PNat.eq hkn.symm ▸ Submodule.subset_span (Set.mem_singleton _)
    · have hP0 : P (v k) = 0 := by
        dsimp [P]; rw [Submodule.starProjection_orthogonal_val,
          Submodule.starProjection_eq_self_iff.mpr (mem_tailSpan_of_ge v (Nat.succ_le_of_lt hkn)),
          sub_self]
      exact hP0 ▸ L.zero_mem
  exact fun x hx ↦ (Submodule.starProjection_eq_self_iff.mpr hx.2) ▸
    (Submodule.topologicalClosure_minimal _ hspan_le
      (L.isClosed_of_finiteDimensional.preimage P.continuous)) hx.1

/-- `H_n ∩ H_{n+1}ᗮ` is finite-dimensional for every `n : ℕ+`. -/
theorem finiteDimensional_tailSpan_inf_orthogonal_succ {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] (v : ℕ+ → H) (n : ℕ+) :
    FiniteDimensional 𝕜 ↥(tailSpan 𝕜 v n ⊓ (tailSpan 𝕜 v (n + 1))ᗮ) :=
  Submodule.finiteDimensional_of_le (tailSpan_inf_orthogonal_succ_le_span v n)

/-- `dim(H_n ∩ H_{n+1}ᗮ) ≤ 1` in `Cardinal` for every `n : ℕ+`. -/
theorem rank_tailSpan_inf_orthogonal_succ_le_one {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] (v : ℕ+ → H) (n : ℕ+) :
    Module.rank 𝕜 ↥(tailSpan 𝕜 v n ⊓ (tailSpan 𝕜 v (n + 1))ᗮ) ≤ 1 :=
  (Submodule.rank_mono (tailSpan_inf_orthogonal_succ_le_span v n)).trans
    ((rank_span_le _).trans (by simp))

/-- `dim(H_n ∩ H_{n+1}ᗮ) ≤ 1` for every `n : ℕ+`. -/
theorem finrank_tailSpan_inf_orthogonal_succ_le_one {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] (v : ℕ+ → H) (n : ℕ+) :
    Module.finrank 𝕜 ↥(tailSpan 𝕜 v n ⊓ (tailSpan 𝕜 v (n + 1))ᗮ) ≤ 1 := by
  refine (Submodule.finrank_mono (tailSpan_inf_orthogonal_succ_le_span v n)).trans ?_
  by_cases h0 : (tailSpan 𝕜 v (n + 1))ᗮ.starProjection (v n) = 0
  · rw [h0, Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot]; exact zero_le_one
  · exact (finrank_span_singleton h0).le

/-- When `H_n ≠ H_{n+1}`, `H_n ∩ H_{n+1}ᗮ` contains a unit vector. -/
theorem exists_norm_one_mem_tailSpan_inf_orthogonal_succ {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] (v : ℕ+ → H) (n : ℕ+)
    (hne : tailSpan 𝕜 v n ≠ tailSpan 𝕜 v (n + 1)) :
    ∃ x : H, x ∈ tailSpan 𝕜 v n ⊓ (tailSpan 𝕜 v (n + 1))ᗮ ∧ ‖x‖ = 1 := by
  have hinf_ne : tailSpan 𝕜 v n ⊓ (tailSpan 𝕜 v (n + 1))ᗮ ≠ ⊥ := fun hbot ↦ by
    have hsup := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection
      (K₁ := tailSpan 𝕜 v (n + 1)) (K₂ := tailSpan 𝕜 v n) (tailSpan_succ_le v n)
    rw [inf_comm, hbot, sup_bot_eq] at hsup
    exact hne hsup.symm
  obtain ⟨z, hz_mem, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne
  refine ⟨((‖z‖ : ℝ)⁻¹ : 𝕜) • z, Submodule.smul_mem _ _ hz_mem, ?_⟩
  rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg z),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz_ne)]

/-- The orthogonal step sequence `(x_n)_{n ≥ 1}`: `x_n = 0` if `H_n = H_{n+1}`, otherwise a unit
vector in `H_n ∩ H_{n+1}ᗮ`. -/
def stepOrthoVec (𝕜 : Type*) {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (v : ℕ+ → H) (n : ℕ+) : H := by
  classical
  exact if h : tailSpan 𝕜 v n = tailSpan 𝕜 v (n + 1) then 0
  else Classical.choose (exists_norm_one_mem_tailSpan_inf_orthogonal_succ v n h)

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

private lemma stepOrthoVec_eq_zero {v : ℕ+ → H} {n : ℕ+}
    (h : tailSpan 𝕜 v n = tailSpan 𝕜 v (n + 1)) : stepOrthoVec 𝕜 v n = 0 := by
  classical
  dsimp [stepOrthoVec]
  split_ifs
  · rfl
  · contradiction

private lemma stepOrthoVec_spec (v : ℕ+ → H) (n : ℕ+)
    (h : tailSpan 𝕜 v n ≠ tailSpan 𝕜 v (n + 1)) :
    stepOrthoVec 𝕜 v n ∈ tailSpan 𝕜 v n ⊓ (tailSpan 𝕜 v (n + 1))ᗮ ∧
      ‖stepOrthoVec 𝕜 v n‖ = 1 := by
  classical
  dsimp [stepOrthoVec]
  split_ifs <;> first
    | contradiction
    | exact Classical.choose_spec (exists_norm_one_mem_tailSpan_inf_orthogonal_succ v n h)

/-- Each vector `stepOrthoVec 𝕜 v n` belongs to `tailSpan 𝕜 v n`. -/
@[simp]
theorem stepOrthoVec_mem_tailSpan (v : ℕ+ → H) (n : ℕ+) :
    stepOrthoVec 𝕜 v n ∈ tailSpan 𝕜 v n := by
  by_cases h : tailSpan 𝕜 v n = tailSpan 𝕜 v (n + 1)
  · exact (stepOrthoVec_eq_zero h) ▸ (tailSpan 𝕜 v n).zero_mem
  · exact (stepOrthoVec_spec v n h).1.1

/-- Each vector `stepOrthoVec 𝕜 v n` is orthogonal to `tailSpan 𝕜 v (n + 1)`. -/
@[simp]
theorem stepOrthoVec_mem_orthogonal_succ (v : ℕ+ → H) (n : ℕ+) :
    stepOrthoVec 𝕜 v n ∈ (tailSpan 𝕜 v (n + 1))ᗮ := by
  by_cases h : tailSpan 𝕜 v n = tailSpan 𝕜 v (n + 1)
  · exact (stepOrthoVec_eq_zero h) ▸ (tailSpan 𝕜 v (n + 1))ᗮ.zero_mem
  · exact (stepOrthoVec_spec v n h).1.2

/-- Each vector `stepOrthoVec 𝕜 v n` belongs to `(tailInfty 𝕜 v)ᗮ`. -/
@[simp]
theorem stepOrthoVec_mem_orthogonal_tailInfty (v : ℕ+ → H) (n : ℕ+) :
    stepOrthoVec 𝕜 v n ∈ (tailInfty 𝕜 v)ᗮ :=
  Submodule.orthogonal_le (tailInfty_le_tailSpan v (n + 1)) (stepOrthoVec_mem_orthogonal_succ v n)

/-- Each vector `stepOrthoVec 𝕜 v n` is either `0` or has norm `1`. -/
theorem norm_stepOrthoVec_eq_zero_or_one (v : ℕ+ → H) (n : ℕ+) :
    stepOrthoVec 𝕜 v n = 0 ∨ ‖stepOrthoVec 𝕜 v n‖ = 1 := by
  by_cases h : tailSpan 𝕜 v n = tailSpan 𝕜 v (n + 1)
  · exact Or.inl (stepOrthoVec_eq_zero h)
  · exact Or.inr (stepOrthoVec_spec v n h).2

/-- Distinct vectors of `stepOrthoVec 𝕜 v` are orthogonal. -/
theorem inner_stepOrthoVec_eq_zero (v : ℕ+ → H) {m n : ℕ+} (hmn : m ≠ n) :
    ⟪stepOrthoVec 𝕜 v m, stepOrthoVec 𝕜 v n⟫_𝕜 = 0 := by
  rcases hmn.lt_or_gt with hlt | hlt
  · exact (Submodule.mem_orthogonal' (tailSpan 𝕜 v (m + 1)) _).mp
      (stepOrthoVec_mem_orthogonal_succ v m) _
      (tailSpan_antitone v hlt (stepOrthoVec_mem_tailSpan v n))
  · exact (Submodule.mem_orthogonal (tailSpan 𝕜 v (n + 1)) _).mp
      (stepOrthoVec_mem_orthogonal_succ v n) _
      (tailSpan_antitone v hlt (stepOrthoVec_mem_tailSpan v m))

/-- For a total sequence `v`, any vector orthogonal to every `stepOrthoVec 𝕜 v n` lies in every
tail subspace `tailSpan 𝕜 v n` (hence in `tailInfty 𝕜 v`). -/
theorem mem_tailSpan_of_forall_inner_stepOrthoVec_eq_zero {v : ℕ+ → H} (hv : IsTotalFamily 𝕜 v)
    {z : H} (hz : ∀ n : ℕ+, ⟪stepOrthoVec 𝕜 v n, z⟫_𝕜 = 0) (n : ℕ+) :
    z ∈ tailSpan 𝕜 v n := by
  suffices hnat : ∀ k : ℕ, z ∈ tailSpan 𝕜 v (⟨k + 1, Nat.succ_pos k⟩ : ℕ+) from
    (PNat.eq (PNat.natPred_add_one n) :
      (⟨n.natPred + 1, Nat.succ_pos _⟩ : ℕ+) = n) ▸ hnat n.natPred
  intro k; induction k with
  | zero => change z ∈ tailSpan 𝕜 v 1; rw [tailSpan_one_eq_top hv]; trivial
  | succ k ih =>
      let n₀ : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
      let M : Submodule 𝕜 H := tailSpan 𝕜 v (n₀ + 1)
      change z ∈ M
      by_cases heq : tailSpan 𝕜 v n₀ = M
      · exact heq ▸ ih
      · have hx_norm : ‖stepOrthoVec 𝕜 v n₀‖ = 1 := (stepOrthoVec_spec v n₀ heq).2
        have hx_ne : stepOrthoVec 𝕜 v n₀ ≠ 0 :=
          fun h0 ↦ by rw [h0, norm_zero] at hx_norm; exact zero_ne_one hx_norm
        have hP_inf : Mᗮ.starProjection z ∈ tailSpan 𝕜 v n₀ ⊓ Mᗮ := by
          refine ⟨?_, Mᗮ.starProjection_apply_mem z⟩
          rw [Submodule.starProjection_orthogonal_val]
          exact (tailSpan 𝕜 v n₀).sub_mem ih (tailSpan_succ_le v n₀ (M.starProjection_apply_mem z))
        have hle := tailSpan_inf_orthogonal_succ_le_span (𝕜 := 𝕜) v n₀
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hle (stepOrthoVec_spec v n₀ heq).1)
        obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp (hle hP_inf)
        have ha_ne : a ≠ 0 := fun h0 ↦ hx_ne (by simpa [h0] using ha.symm)
        have hPz_span : Mᗮ.starProjection z = (b * a⁻¹) • stepOrthoVec 𝕜 v n₀ := by
          rw [← hb, ← ha, smul_smul, mul_assoc, inv_mul_cancel₀ ha_ne, mul_one]
        have hinner_eq : ⟪stepOrthoVec 𝕜 v n₀, Mᗮ.starProjection z⟫_𝕜 = 0 := by
          rw [Submodule.starProjection_orthogonal_val, inner_sub_right, hz n₀, zero_sub,
            neg_eq_zero]
          exact (Submodule.mem_orthogonal' M _).mp (stepOrthoVec_mem_orthogonal_succ v n₀) _
            (M.starProjection_apply_mem z)
        rw [hPz_span, inner_smul_right, inner_self_eq_norm_sq_to_K, hx_norm] at hinner_eq
        have hba : b * a⁻¹ = 0 := by simpa using hinner_eq
        have hPz0 : Mᗮ.starProjection z = 0 := by rw [hPz_span, hba, zero_smul]
        rw [Submodule.starProjection_orthogonal_val, sub_eq_zero] at hPz0
        exact hPz0 ▸ M.starProjection_apply_mem z

/-- For a total sequence `v`, any vector in `(tailInfty 𝕜 v)ᗮ` orthogonal to every
`stepOrthoVec 𝕜 v n` is zero. -/
theorem eq_zero_of_mem_orthogonal_tailInfty_of_forall_inner_stepOrthoVec_eq_zero
    {v : ℕ+ → H} (hv : IsTotalFamily 𝕜 v) {z : H} (hz_orth : z ∈ (tailInfty 𝕜 v)ᗮ)
    (hz : ∀ n : ℕ+, ⟪stepOrthoVec 𝕜 v n, z⟫_𝕜 = 0) : z = 0 :=
  Submodule.disjoint_def.mp (tailInfty 𝕜 v).orthogonal_disjoint z
    ((Submodule.mem_iInf (tailSpan 𝕜 v)).mpr
      (mem_tailSpan_of_forall_inner_stepOrthoVec_eq_zero hv hz))
    hz_orth

end StepOrthoVec

/-! ### Countable orthonormal basis `(y_n)` for `H_∞` -/

section TailInftyOrthoSeq

private lemma countable_orthonormal_set_of_separable {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [TopologicalSpace.SeparableSpace H]
    {s : Set H} (hs : Orthonormal 𝕜 ((↑) : s → H)) : s.Countable := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense H
  have hchoice : ∀ x : s, ∃ d ∈ D, dist (x : H) d < 1 / 2 := fun x ↦ by
    obtain ⟨d, hd_ball, hd_D⟩ := hD_dense.inter_open_nonempty
      (Metric.ball (x : H) (1 / 2)) Metric.isOpen_ball ⟨x, Metric.mem_ball_self (by norm_num)⟩
    exact ⟨d, hd_D, by simpa [Metric.mem_ball, dist_comm] using hd_ball⟩
  let f : s → D := fun x ↦ ⟨Classical.choose (hchoice x), (Classical.choose_spec (hchoice x)).1⟩
  have hf_inj : Function.Injective f := fun x y hxy ↦ by
    by_contra hne
    have hsq : ‖(x : H) - (y : H)‖ ^ 2 = 2 := by
      rw [@norm_sub_sq 𝕜, hs.2 hne, hs.norm_eq_one x, hs.norm_eq_one y]; simp; norm_num
    have h1 : (1 : ℝ) < dist (x : H) (y : H) := dist_eq_norm (x : H) (y : H) ▸
      (sq_lt_sq₀ (by norm_num) (norm_nonneg _)).mp (by rw [hsq]; norm_num)
    have hfd : Classical.choose (hchoice x) = Classical.choose (hchoice y) :=
      congrArg Subtype.val hxy
    have htri : dist (x : H) (y : H) ≤ dist (x : H) (Classical.choose (hchoice x)) +
        dist (y : H) (Classical.choose (hchoice y)) :=
      (dist_triangle _ _ _).trans_eq (congrArg₂ (· + ·) rfl (by rw [hfd, dist_comm]))
    linarith [(Classical.choose_spec (hchoice x)).2, (Classical.choose_spec (hchoice y)).2]
  have : Countable D := hD_count.to_subtype
  exact Set.countable_coe_iff.mp hf_inj.countable

/-- Any separable Hilbert space admits a countable orthonormal (padded by `0`) sequence whose
orthogonal complement is trivial. -/
theorem exists_countable_orthonormal_seq_of_separable (𝕜 M : Type*) [RCLike 𝕜]
    [NormedAddCommGroup M] [InnerProductSpace 𝕜 M] [CompleteSpace M]
    [TopologicalSpace.SeparableSpace M] :
    ∃ y : ℕ+ → M, (∀ n, y n = 0 ∨ ‖y n‖ = 1) ∧
      (∀ {m n : ℕ+}, m ≠ n → ⟪y m, y n⟫_𝕜 = 0) ∧
      (∀ z : M, (∀ n : ℕ+, ⟪y n, z⟫_𝕜 = 0) → z = 0) := by
  obtain ⟨w, bw, hbw⟩ := exists_hilbertBasis 𝕜 M
  have hw_ortho : Orthonormal 𝕜 ((↑) : w → M) := by simp [← hbw, bw.orthonormal]
  have : Countable w := (countable_orthonormal_set_of_separable hw_ortho).to_subtype
  obtain ⟨e_nat, he_inj⟩ := Countable.exists_injective_nat w
  let e : w → ℕ+ := fun a ↦ ⟨e_nat a + 1, Nat.succ_pos _⟩
  have he_inj' : Function.Injective e :=
    fun _ _ hab ↦ he_inj (Nat.succ.inj (congrArg PNat.val hab))
  classical
  let y : ℕ+ → M := fun n ↦
    if h : ∃ a : ↥w, e a = n then ((Classical.choose h : ↥w) : M) else 0
  refine ⟨y, fun n ↦ ?_, fun {m n} hmn ↦ ?_, fun z hz ↦ ?_⟩
  · dsimp [y]; split_ifs with h
    · exact Or.inr (hw_ortho.norm_eq_one (Classical.choose h))
    · exact Or.inl rfl
  · dsimp [y]; split_ifs with hm hn <;> try simp
    exact hw_ortho.2 fun heq ↦ hmn (by rw [← Classical.choose_spec hm, ← Classical.choose_spec hn,
      heq])
  · refine bw.repr.injective (lp.ext (funext fun a ↦ ?_))
    have hy_eq : y (e a) = (a : M) := by
      dsimp [y]; split_ifs with h'
      · exact congrArg Subtype.val (he_inj' (Classical.choose_spec h'))
      · exact False.elim (h' ⟨a, rfl⟩)
    have hrz := hz (e a)
    rw [hy_eq, ← hbw] at hrz
    simp [HilbertBasis.repr_apply_apply, hrz]

/-- A countable orthonormal (padded by `0`) sequence `(y_n)_{n ≥ 1}` spanning `tailInfty 𝕜 v`
when `v` is total in `H` (or `0` otherwise). -/
def tailInftyOrthoSeq (𝕜 : Type*) {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (v : ℕ+ → H) (n : ℕ+) : H := by
  classical
  exact if h : IsTotalFamily 𝕜 v then
    have : TopologicalSpace.SeparableSpace H := h.separableSpace
    ((Classical.choose (exists_countable_orthonormal_seq_of_separable
      𝕜 ↥(tailInfty 𝕜 v)) n : ↥(tailInfty 𝕜 v)) : H)
  else 0

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Every term of `tailInftyOrthoSeq 𝕜 v` lies in `tailInfty 𝕜 v`. -/
theorem tailInftyOrthoSeq_mem_tailInfty (v : ℕ+ → H) (n : ℕ+) :
    tailInftyOrthoSeq 𝕜 v n ∈ tailInfty 𝕜 v := by
  classical
  dsimp [tailInftyOrthoSeq]; split_ifs
  · exact Subtype.coe_prop _
  · exact (tailInfty 𝕜 v).zero_mem

/-- Every term of `tailInftyOrthoSeq 𝕜 v` is either `0` or has norm `1`. -/
theorem norm_tailInftyOrthoSeq_eq_zero_or_one (v : ℕ+ → H) (n : ℕ+) :
    tailInftyOrthoSeq 𝕜 v n = 0 ∨ ‖tailInftyOrthoSeq 𝕜 v n‖ = 1 := by
  classical
  dsimp [tailInftyOrthoSeq]; split_ifs with h
  · have : TopologicalSpace.SeparableSpace H := h.separableSpace
    rcases (Classical.choose_spec (exists_countable_orthonormal_seq_of_separable
      𝕜 ↥(tailInfty 𝕜 v))).1 n with h0 | h1
    · exact Or.inl (congrArg Subtype.val h0)
    · exact Or.inr (by simpa using h1)
  · exact Or.inl rfl

/-- Distinct terms of `tailInftyOrthoSeq 𝕜 v` are orthogonal. -/
theorem inner_tailInftyOrthoSeq_eq_zero (v : ℕ+ → H) {m n : ℕ+} (hmn : m ≠ n) :
    ⟪tailInftyOrthoSeq 𝕜 v m, tailInftyOrthoSeq 𝕜 v n⟫_𝕜 = 0 := by
  classical
  dsimp [tailInftyOrthoSeq]; split_ifs with h
  · have : TopologicalSpace.SeparableSpace H := h.separableSpace
    exact (Classical.choose_spec (exists_countable_orthonormal_seq_of_separable
      𝕜 ↥(tailInfty 𝕜 v))).2.1 hmn
  · simp

/-- Any vector in `tailInfty 𝕜 v` orthogonal to every term of `tailInftyOrthoSeq 𝕜 v` is `0`. -/
theorem eq_zero_of_mem_tailInfty_of_forall_inner_tailInftyOrthoSeq_eq_zero
    {v : ℕ+ → H} (hv : IsTotalFamily 𝕜 v) {z : H} (hz_mem : z ∈ tailInfty 𝕜 v)
    (hz : ∀ n : ℕ+, ⟪tailInftyOrthoSeq 𝕜 v n, z⟫_𝕜 = 0) : z = 0 := by
  have : TopologicalSpace.SeparableSpace H := hv.separableSpace
  let y := Classical.choose (exists_countable_orthonormal_seq_of_separable 𝕜 ↥(tailInfty 𝕜 v))
  have hy_spec :=
    Classical.choose_spec (exists_countable_orthonormal_seq_of_separable 𝕜 ↥(tailInfty 𝕜 v))
  have hz' : ∀ n : ℕ+, ⟪y n, (⟨z, hz_mem⟩ : ↥(tailInfty 𝕜 v))⟫_𝕜 = 0 := fun n ↦ by
    have hyn : (y n : H) = tailInftyOrthoSeq 𝕜 v n := by
      classical
      dsimp [tailInftyOrthoSeq, y]; split_ifs; rfl
    change ⟪(y n : H), z⟫_𝕜 = 0; rw [hyn, hz n]
  exact congrArg Subtype.val (hy_spec.2.2 ⟨z, hz_mem⟩ hz')

end TailInftyOrthoSeq

/-! ### Interleaved orthonormal basis `(u_n)` with `u_n ∈ H_{\lceil n/2 \rceil}` -/

section InterleavedOrthoSeq

/-- Interleaved sequence `u_{2n-1} = x_n`, `u_{2n} = y_n` combining `stepOrthoVec 𝕜 v`
and `tailInftyOrthoSeq 𝕜 v`. -/
def interleavedOrthoSeq (𝕜 : Type*) {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (v : ℕ+ → H) (n : ℕ+) : H :=
  if h : Even (n : ℕ) then
    tailInftyOrthoSeq 𝕜 v (⟨(n : ℕ) / 2, by obtain ⟨_, _⟩ := h; have := n.pos; omega⟩ : ℕ+)
  else
    stepOrthoVec 𝕜 v (⟨((n : ℕ) + 1) / 2, by have := n.pos; omega⟩ : ℕ+)

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- At odd indices `2n - 1`, `interleavedOrthoSeq 𝕜 v` evaluates to `stepOrthoVec 𝕜 v n`. -/
theorem interleavedOrthoSeq_two_mul_sub_one (v : ℕ+ → H) (n : ℕ+) :
    interleavedOrthoSeq 𝕜 v (⟨2 * (n : ℕ) - 1, by have := n.pos; omega⟩ : ℕ+) =
      stepOrthoVec 𝕜 v n := by
  let m : ℕ+ := ⟨2 * (n : ℕ) - 1, by have := n.pos; omega⟩
  have hodd : ¬ Even (m : ℕ) := by
    have := n.pos; change ¬ Even (2 * (n : ℕ) - 1); rw [Nat.even_iff]; omega
  change interleavedOrthoSeq 𝕜 v m = stepOrthoVec 𝕜 v n
  simp only [interleavedOrthoSeq, hodd, ↓reduceDIte]
  exact congrArg (stepOrthoVec 𝕜 v)
    (PNat.eq (by change (2 * (n : ℕ) - 1 + 1) / 2 = (n : ℕ); have := n.pos; omega))

/-- At even indices `2n`, `interleavedOrthoSeq 𝕜 v` evaluates to `tailInftyOrthoSeq 𝕜 v n`. -/
@[simp]
theorem interleavedOrthoSeq_two_mul (v : ℕ+ → H) (n : ℕ+) :
    interleavedOrthoSeq 𝕜 v (2 * n) = tailInftyOrthoSeq 𝕜 v n := by
  have hev : Even (((2 * n : ℕ+) : ℕ)) := ⟨(n : ℕ), by simp [PNat.mul_coe]; ring⟩
  simp only [interleavedOrthoSeq, hev, ↓reduceDIte]
  exact congrArg (tailInftyOrthoSeq 𝕜 v) (PNat.eq (by simp [PNat.mul_coe]))

/-- Every term `u_n` lies in `H_{\lceil n/2 \rceil} = tailSpan 𝕜 v ⟨(n + 1) / 2, _⟩`. -/
theorem interleavedOrthoSeq_mem_tailSpan (v : ℕ+ → H) (n : ℕ+) :
    interleavedOrthoSeq 𝕜 v n ∈
      tailSpan 𝕜 v (⟨((n : ℕ) + 1) / 2, by have := n.pos; omega⟩ : ℕ+) := by
  dsimp [interleavedOrthoSeq]; split_ifs
  · exact tailInfty_le_tailSpan v _ (tailInftyOrthoSeq_mem_tailInfty v _)
  · exact stepOrthoVec_mem_tailSpan v _

/-- Every term `u_n` is either `0` or has norm `1`. -/
theorem norm_interleavedOrthoSeq_eq_zero_or_one (v : ℕ+ → H) (n : ℕ+) :
    interleavedOrthoSeq 𝕜 v n = 0 ∨ ‖interleavedOrthoSeq 𝕜 v n‖ = 1 := by
  dsimp [interleavedOrthoSeq]; split_ifs
  · exact norm_tailInftyOrthoSeq_eq_zero_or_one v _
  · exact norm_stepOrthoVec_eq_zero_or_one v _

/-- Every term `u_n` satisfies `‖u_n‖ ≤ 1`. -/
@[simp]
theorem norm_interleavedOrthoSeq_le_one (v : ℕ+ → H) (n : ℕ+) :
    ‖interleavedOrthoSeq 𝕜 v n‖ ≤ 1 := by
  rcases norm_interleavedOrthoSeq_eq_zero_or_one (𝕜 := 𝕜) v n with h | h <;> simp [h]

/-- Distinct terms of `interleavedOrthoSeq 𝕜 v` are orthogonal. -/
theorem inner_interleavedOrthoSeq_eq_zero (v : ℕ+ → H) {m n : ℕ+} (hmn : m ≠ n) :
    ⟪interleavedOrthoSeq 𝕜 v m, interleavedOrthoSeq 𝕜 v n⟫_𝕜 = 0 := by
  dsimp [interleavedOrthoSeq]
  by_cases hm : Even (m : ℕ) <;> by_cases hn : Even (n : ℕ) <;> simp only [hm, hn, ↓reduceDIte]
  · refine inner_tailInftyOrthoSeq_eq_zero v fun heq ↦ hmn (PNat.eq ?_)
    have heq' : (m : ℕ) / 2 = (n : ℕ) / 2 := congrArg PNat.val heq
    obtain ⟨_, _⟩ := hm; obtain ⟨_, _⟩ := hn; omega
  · exact (Submodule.mem_orthogonal (tailInfty 𝕜 v) _).mp
      (stepOrthoVec_mem_orthogonal_tailInfty v _) _ (tailInftyOrthoSeq_mem_tailInfty v _)
  · exact (Submodule.mem_orthogonal' (tailInfty 𝕜 v) _).mp
      (stepOrthoVec_mem_orthogonal_tailInfty v _) _ (tailInftyOrthoSeq_mem_tailInfty v _)
  · refine inner_stepOrthoVec_eq_zero v fun heq ↦ hmn (PNat.eq ?_)
    have heq' : ((m : ℕ) + 1) / 2 = ((n : ℕ) + 1) / 2 := congrArg PNat.val heq
    rw [Nat.even_iff] at hm hn; omega

/-- For a total sequence `v`, only `0` is orthogonal to every `interleavedOrthoSeq 𝕜 v n`. -/
theorem eq_zero_of_forall_inner_interleavedOrthoSeq_eq_zero {v : ℕ+ → H}
    (hv : IsTotalFamily 𝕜 v) {z : H}
    (hz : ∀ n : ℕ+, ⟪interleavedOrthoSeq 𝕜 v n, z⟫_𝕜 = 0) : z = 0 := by
  let M : Submodule 𝕜 H := tailInfty 𝕜 v
  have hz₁ : M.starProjection z = 0 := by
    refine eq_zero_of_mem_tailInfty_of_forall_inner_tailInftyOrthoSeq_eq_zero hv
      (M.starProjection_apply_mem z) fun n ↦ ?_
    have hsplit : z = M.starProjection z + Mᗮ.starProjection z := by
      rw [Submodule.starProjection_orthogonal_val, add_sub_cancel]
    have hyz₂ : ⟪tailInftyOrthoSeq 𝕜 v n, Mᗮ.starProjection z⟫_𝕜 = 0 :=
      (Submodule.mem_orthogonal M _).mp (Mᗮ.starProjection_apply_mem z) _
        (tailInftyOrthoSeq_mem_tailInfty v n)
    have hyz := (interleavedOrthoSeq_two_mul (𝕜 := 𝕜) v n) ▸ hz (2 * n)
    rwa [hsplit, inner_add_right, hyz₂, add_zero] at hyz
  have hz_orth : z ∈ Mᗮ := by
    have hsub := M.sub_starProjection_mem_orthogonal z
    rwa [hz₁, sub_zero] at hsub
  exact eq_zero_of_mem_orthogonal_tailInfty_of_forall_inner_stepOrthoVec_eq_zero hv hz_orth
    fun n ↦ (interleavedOrthoSeq_two_mul_sub_one (𝕜 := 𝕜) v n) ▸ hz _

/-- **Orthonormal expansion in `(u_n)`**: for every `z : H`, `∑' n, ⟪u_n, z⟫ u_n = z`
unconditionally in `H`. -/
theorem hasSum_inner_smul_interleavedOrthoSeq {v : ℕ+ → H} (hv : IsTotalFamily 𝕜 v) (z : H) :
    HasSum (fun n : ℕ+ ↦ ⟪interleavedOrthoSeq 𝕜 v n, z⟫_𝕜 • interleavedOrthoSeq 𝕜 v n) z := by
  let u := interleavedOrthoSeq 𝕜 v
  let S : Set ℕ+ := {n : ℕ+ | u n ≠ 0}
  have hu_ortho : Orthonormal 𝕜 (fun s : S ↦ u s) :=
    ⟨fun s ↦ (norm_interleavedOrthoSeq_eq_zero_or_one v s.val).resolve_left s.property,
     fun s t hst ↦ inner_interleavedOrthoSeq_eq_zero v (Subtype.coe_ne_coe.mpr hst)⟩
  have hu_bot : (Submodule.span 𝕜 (Set.range fun s : S ↦ u s))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro w hw
    refine eq_zero_of_forall_inner_interleavedOrthoSeq_eq_zero hv fun n ↦ ?_
    by_cases h0 : u n = 0
    · dsimp only [u] at h0; rw [h0, inner_zero_left]
    · exact (Submodule.mem_orthogonal _ _).mp hw _ (Submodule.subset_span ⟨⟨n, h0⟩, rfl⟩)
  let b : HilbertBasis S 𝕜 H := HilbertBasis.mkOfOrthogonalEqBot hu_ortho hu_bot
  have hb_sum : HasSum (fun s : S ↦ ⟪u s, z⟫_𝕜 • u s) z := by
    have h := b.hasSum_repr z
    have hb_coe : ∀ s : S, b s = u s := fun s ↦ by rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
    simp_rw [b.repr_apply_apply, hb_coe] at h; exact h
  exact (hasSum_subtype_iff_of_support_subset (s := S) (f := fun n ↦ ⟪u n, z⟫_𝕜 • u n)
    fun n hn (h0 : u n = 0) ↦ hn (by dsimp only; rw [h0, smul_zero])).mp hb_sum

end InterleavedOrthoSeq

/-! ### Nontrivial `H_∞` and `H_∞ᗮ` witness in `ℓ²(ℕ+, ℂ)` -/

section NontrivialTailInftyWitness

/-- A total sequence in `lp (fun _ : ℕ+ ↦ ℂ) 2` for which both `H_∞` and `H_∞ᗮ` are nontrivial:
even terms equal `e_1` repeatedly and odd terms `2m - 1` equal `m⁻¹ e_{m+1}`. -/
def nontrivialTailInftySeq (n : ℕ+) : lp (fun _ : ℕ+ ↦ ℂ) 2 :=
  if Even (n : ℕ) then lp.single 2 (1 : ℕ+) (1 : ℂ)
  else (((((n : ℕ) + 1) / 2 : ℕ) : ℂ)⁻¹) •
    lp.single 2 (Nat.succPNat (((n : ℕ) + 1) / 2)) (1 : ℂ)

/-- Even terms of `nontrivialTailInftySeq` equal `e_1`. -/
@[simp]
theorem nontrivialTailInftySeq_two_mul (n : ℕ+) :
    nontrivialTailInftySeq (2 * n) = lp.single 2 (1 : ℕ+) (1 : ℂ) :=
  ite_eq_left_iff.mpr fun h' ↦ absurd ⟨(n : ℕ), by simp [PNat.mul_coe]; ring⟩ h'

/-- Odd terms of `nontrivialTailInftySeq` at `n` with `¬ Even (n : ℕ)` equal
`(((n + 1) / 2 : ℕ) : ℂ)⁻¹ • e_{(n + 1) / 2 + 1}`. -/
theorem nontrivialTailInftySeq_of_not_even {n : ℕ+} (hn : ¬ Even (n : ℕ)) :
    nontrivialTailInftySeq n =
      (((((n : ℕ) + 1) / 2 : ℕ) : ℂ)⁻¹) •
        lp.single 2 (Nat.succPNat (((n : ℕ) + 1) / 2)) (1 : ℂ) := by
  rw [nontrivialTailInftySeq, ite_eq_right_iff.mpr fun h ↦ absurd h hn]

/-- Odd terms `2 * m - 1` of `nontrivialTailInftySeq` equal `m⁻¹ • e_{m+1}`. -/
theorem nontrivialTailInftySeq_two_mul_sub_one (m : ℕ+) :
    nontrivialTailInftySeq (⟨2 * (m : ℕ) - 1, by have := m.pos; omega⟩ : ℕ+) =
      (((m : ℕ) : ℂ)⁻¹) • lp.single 2 (Nat.succPNat (m : ℕ)) (1 : ℂ) := by
  let n : ℕ+ := ⟨2 * (m : ℕ) - 1, by have := m.pos; omega⟩
  have hodd : ¬ Even (n : ℕ) := by
    have := m.pos; change ¬ Even (2 * (m : ℕ) - 1); rw [Nat.even_iff]; omega
  have hdiv : ((n : ℕ) + 1) / 2 = (m : ℕ) := by
    have := m.pos; change (2 * (m : ℕ) - 1 + 1) / 2 = (m : ℕ); omega
  change nontrivialTailInftySeq n = _
  rw [nontrivialTailInftySeq_of_not_even hodd, hdiv]

/-- `nontrivialTailInftySeq` is total in `lp (fun _ : ℕ+ ↦ ℂ) 2`. -/
theorem isTotalFamily_nontrivialTailInftySeq :
    IsTotalFamily ℂ nontrivialTailInftySeq := by
  rw [isTotalFamily_iff_forall_inner_eq_zero]; intro x hx; ext k
  by_cases hk1 : k = 1
  · subst hk1; have h0 := hx 2
    have h2 : nontrivialTailInftySeq 2 = lp.single 2 (1 : ℕ+) (1 : ℂ) :=
      ite_eq_left_iff.mpr fun h' ↦ absurd ⟨1, rfl⟩ h'
    rw [h2, lp.inner_single_left] at h0; simpa using h0
  · let m : ℕ := k.natPred
    have hm_pos : 0 < m := by
      have h1 : 1 < (k : ℕ) := lt_of_le_of_ne k.pos (fun h ↦ hk1 (PNat.eq h.symm))
      have := PNat.natPred_add_one k; omega
    let n : ℕ+ := ⟨2 * m - 1, by omega⟩
    have hodd : ¬ Even (n : ℕ) := by change ¬ Even (2 * m - 1); rw [Nat.even_iff]; omega
    have hk_eq : Nat.succPNat (((n : ℕ) + 1) / 2) = k := by
      apply PNat.eq; rw [Nat.succPNat_coe]
      change (2 * m - 1 + 1) / 2 + 1 = (k : ℕ); have := PNat.natPred_add_one k; omega
    have h0 := hx n
    rw [nontrivialTailInftySeq, ite_eq_right_iff.mpr (fun h ↦ absurd h hodd), hk_eq,
      inner_smul_left, map_inv₀, RCLike.conj_natCast, lp.inner_single_left] at h0
    have hdiv_pos : 0 < ((n : ℕ) + 1) / 2 := by have := n.pos; omega
    have hinv_ne : (((((n : ℕ) + 1) / 2 : ℕ) : ℂ)⁻¹) ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr hdiv_pos.ne')
    simpa using (mul_eq_zero.mp h0).resolve_left hinv_ne

/-- `e_1` belongs to `tailInfty ℂ nontrivialTailInftySeq`, so `H_∞ ≠ ⊥`. -/
theorem nontrivial_tailInfty_nontrivialTailInftySeq :
    tailInfty ℂ nontrivialTailInftySeq ≠ ⊥ := by
  intro hbot
  let e₁ : lp (fun _ : ℕ+ ↦ ℂ) 2 := lp.single 2 (1 : ℕ+) (1 : ℂ)
  have he₁_mem : e₁ ∈ tailInfty ℂ nontrivialTailInftySeq := by
    rw [tailInfty_def, Submodule.mem_iInf]; intro n
    dsimp [e₁]; rw [← nontrivialTailInftySeq_two_mul n]
    exact mem_tailSpan_of_ge nontrivialTailInftySeq
      (show n ≤ 2 * n by change (n : ℕ) ≤ 2 * (n : ℕ); omega)
  rw [hbot, Submodule.mem_bot] at he₁_mem
  exact one_ne_zero (by simpa [e₁] using congrArg (fun f ↦ f 1) he₁_mem : (1 : ℂ) = 0)

/-- `e_2` belongs to `(tailInfty ℂ nontrivialTailInftySeq)ᗮ`, so `H_∞ᗮ ≠ ⊥`. -/
theorem nontrivial_orthogonal_tailInfty_nontrivialTailInftySeq :
    (tailInfty ℂ nontrivialTailInftySeq)ᗮ ≠ ⊥ := by
  intro hbot
  let e₂ : lp (fun _ : ℕ+ ↦ ℂ) 2 := lp.single 2 (2 : ℕ+) (1 : ℂ)
  have he₂_orth : e₂ ∈ (tailInfty ℂ nontrivialTailInftySeq)ᗮ := by
    refine Submodule.orthogonal_le (tailInfty_le_tailSpan nontrivialTailInftySeq 2) ?_
    rw [tailSpan_def, Submodule.mem_orthogonal]; intro u hu
    have hzero_on_span : ∀ w ∈ Submodule.span ℂ
        (nontrivialTailInftySeq '' {k : ℕ+ | (2 : ℕ) ≤ (k : ℕ)}), ⟪w, e₂⟫_ℂ = 0 := by
      intro w hw; refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
        (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hw
      rintro _ ⟨k, hk, rfl⟩
      rw [nontrivialTailInftySeq]; split_ifs with hev
      · rw [lp.inner_single_left]; simp [e₂]
      · rw [inner_smul_left, lp.inner_single_left]
        have hk_ge3 : 3 ≤ (k : ℕ) := by
          have : (2 : ℕ) ≤ (k : ℕ) := hk; rw [Nat.even_iff] at hev; omega
        have hne : Nat.succPNat (((k : ℕ) + 1) / 2) ≠ (2 : ℕ+) := fun heq ↦ by
          have hval := congrArg PNat.val heq; rw [Nat.succPNat_coe, PNat.val_ofNat] at hval; omega
        simp [e₂, hne]
    exact closure_minimal (fun w hw ↦ hzero_on_span w hw)
      (isClosed_eq (continuous_id.inner continuous_const) continuous_const) hu
  rw [hbot, Submodule.mem_bot] at he₂_orth
  exact one_ne_zero (by simpa [e₂] using congrArg (fun f ↦ f 2) he₂_orth : (1 : ℂ) = 0)

end NontrivialTailInftyWitness

end InnerProductSpace
