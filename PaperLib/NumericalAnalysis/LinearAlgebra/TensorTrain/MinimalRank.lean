module

public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain.Rank

/-!
# Constructive Minimal Tensor-Train Rank Existence Over Arbitrary Fields

Constructive existence of exact minimal-rank tensor-train (TT) decompositions over arbitrary
fields (Holtz–Rohwedder–Schneider) under standard Lean axioms, together with the characterization
of exact prefix-unfolding rank (`HasTTRank`) as the unique pointwise minimum (`IsLeast`) among all
admissible TT bond-rank profiles and sharpness at `d = 0`.

## Main declarations

* `TensorTrain.canonicalTTRank`, `TensorTrain.canonicalTTRank_def`,
  `TensorTrain.canonicalTTRank_apply`, `TensorTrain.canonicalTTRank_zero_of_ne_zero`,
  `TensorTrain.canonicalTTRank_last_of_ne_zero`,
  `TensorTrain.neZero_canonicalTTRank_zero_of_ne_zero`,
  `TensorTrain.neZero_canonicalTTRank_last_of_ne_zero`.
* `TensorTrain.hasTTRank_canonicalTTRank_of_ne_zero`,
  `TensorTrain.exists_ttDecomposition_canonicalTTRank_of_ne_zero`,
  `TensorTrain.exists_ttDecomposition_canonicalTTRank`,
  `TensorTrain.admitsTTWithRanks_canonicalTTRank_of_ne_zero`,
  `TensorTrain.admitsTTWithRanks_of_hasTTRank`,
  `TensorTrain.isLeast_admitsTTWithRanks_of_hasTTRank`,
  `TensorTrain.hasTTRank_iff_isLeast_admitsTTWithRanks`.
* `TensorTrain.exists_canonicalTTRank_identity_fin_two`,
  `TensorTrain.exists_not_admitsTTWithRanks_zero_modes`.

## References

* Mathias Oster, Leon Sallandt, Reinhold Schneider, *Approximating Optimal feedback Controllers
  of Finite Horizon Control Problems Using Hierarchical Tensor Formats*, arXiv:2104.06108 (2021)
  (source licensed under CC BY 4.0).
-/

public section

namespace TensorTrain

/-! ### 1. Canonical prefix-unfolding rank profile -/

section CanonicalRank
variable {d : ℕ} {n : Fin d → ℕ} {R : Type*}

/-- The canonical prefix-unfolding rank profile `k ↦ (prefixUnfolding X k.1).rank` of a multiway
tensor `X : ((q : Fin d) → Fin (n q)) → R`. -/
noncomputable def canonicalTTRank [CommSemiring R]
    (X : ((q : Fin d) → Fin (n q)) → R) (k : Fin (d + 1)) : ℕ :=
  (prefixUnfolding X k.val).rank

/-- Definitional expansion of `TensorTrain.canonicalTTRank`. -/
theorem canonicalTTRank_def [CommSemiring R] (X : ((q : Fin d) → Fin (n q)) → R) :
    canonicalTTRank X = fun k ↦ (prefixUnfolding X k.val).rank := by rfl

/-- Evaluation of `TensorTrain.canonicalTTRank` at bond index `k`. -/
@[simp, grind =] theorem canonicalTTRank_apply [CommSemiring R]
    (X : ((q : Fin d) → Fin (n q)) → R) (k : Fin (d + 1)) :
    canonicalTTRank X k = (prefixUnfolding X k.val).rank := by rfl

/-- Left boundary value `canonicalTTRank X 0 = 1` for any nonzero tensor over a domain. -/
theorem canonicalTTRank_zero_of_ne_zero [CommRing R] [IsDomain R]
    {X : ((q : Fin d) → Fin (n q)) → R} (hX : X ≠ 0) : canonicalTTRank X 0 = 1 := by
  rw [canonicalTTRank_apply]; exact rank_prefixUnfolding_zero_of_ne_zero hX

/-- Right boundary value `canonicalTTRank X (Fin.last d) = 1` for any nonzero tensor over a
domain. -/
theorem canonicalTTRank_last_of_ne_zero [CommRing R] [IsDomain R]
    {X : ((q : Fin d) → Fin (n q)) → R} (hX : X ≠ 0) :
    canonicalTTRank X (Fin.last d) = 1 := by
  rw [canonicalTTRank_apply]; exact rank_prefixUnfolding_last_of_ne_zero hX

/-- `NeZero` witness at bond `0` for `canonicalTTRank X` when `X ≠ 0`. -/
theorem neZero_canonicalTTRank_zero_of_ne_zero [CommRing R] [IsDomain R]
    {X : ((q : Fin d) → Fin (n q)) → R} (hX : X ≠ 0) : NeZero (canonicalTTRank X 0) :=
  ⟨by rw [canonicalTTRank_zero_of_ne_zero hX]; exact one_ne_zero⟩

/-- `NeZero` witness at bond `Fin.last d` for `canonicalTTRank X` when `X ≠ 0`. -/
theorem neZero_canonicalTTRank_last_of_ne_zero [CommRing R] [IsDomain R]
    {X : ((q : Fin d) → Fin (n q)) → R} (hX : X ≠ 0) :
    NeZero (canonicalTTRank X (Fin.last d)) :=
  ⟨by rw [canonicalTTRank_last_of_ne_zero hX]; exact one_ne_zero⟩

/-- Left boundary `NeZero` instance for `canonicalTTRank X` when `[NeZero X]`. -/
instance instNeZeroCanonicalTTRankZero [CommRing R] [IsDomain R]
    (X : ((q : Fin d) → Fin (n q)) → R) [NeZero X] : NeZero (canonicalTTRank X 0) :=
  neZero_canonicalTTRank_zero_of_ne_zero (NeZero.ne X)

/-- Right boundary `NeZero` instance for `canonicalTTRank X` when `[NeZero X]`. -/
instance instNeZeroCanonicalTTRankLast [CommRing R] [IsDomain R]
    (X : ((q : Fin d) → Fin (n q)) → R) [NeZero X] :
    NeZero (canonicalTTRank X (Fin.last d)) :=
  neZero_canonicalTTRank_last_of_ne_zero (NeZero.ne X)

end CanonicalRank

/-! ### 2. Constructive minimal-rank TT decomposition over arbitrary fields -/

section MinimalRankOverField
variable {d : ℕ} {n : Fin d → ℕ} {K : Type*} [Field K]

/-- Every nonzero tensor `X` over a field `K` satisfies `HasTTRank (canonicalTTRank X) X`. -/
theorem hasTTRank_canonicalTTRank_of_ne_zero {X : ((q : Fin d) → Fin (n q)) → K} (hX : X ≠ 0) :
    HasTTRank (canonicalTTRank X) X :=
  (hasTTRank_def (canonicalTTRank X) X).mpr
    ⟨canonicalTTRank_zero_of_ne_zero hX, canonicalTTRank_last_of_ne_zero hX,
      fun k ↦ (canonicalTTRank_apply X k).symm⟩

private def snocRow {d : ℕ} {n : Fin d → ℕ} {k : ℕ} (hk : k < d)
    (u : (q : {q : Fin d // q.val < k}) → Fin (n q.val)) (s : Fin (n ⟨k, hk⟩)) :
    (q : {q : Fin d // q.val < k + 1}) → Fin (n q.val) :=
  fun ⟨q, _⟩ ↦
    if hlt : q.val < k then u ⟨q, hlt⟩
    else Fin.cast (congr_arg n (Fin.ext (show k = q.val by omega))) s

private def consCol {d : ℕ} {n : Fin d → ℕ} {k : ℕ} (hk : k < d)
    (s : Fin (n ⟨k, hk⟩)) (v : (q : {q : Fin d // k + 1 ≤ q.val}) → Fin (n q.val)) :
    (q : {q : Fin d // k ≤ q.val}) → Fin (n q.val) :=
  fun ⟨q, _⟩ ↦
    if heq : q.val = k then Fin.cast (congr_arg n (Fin.ext heq.symm)) s
    else v ⟨q, by omega⟩

private lemma spliceIdx_snocRow_eq_consCol {d : ℕ} {n : Fin d → ℕ} {k : ℕ} (hk : k < d)
    (u : (q : {q : Fin d // q.val < k}) → Fin (n q.val)) (s : Fin (n ⟨k, hk⟩))
    (v : (q : {q : Fin d // k + 1 ≤ q.val}) → Fin (n q.val)) :
    spliceIdx (k + 1) (snocRow hk u s) v = spliceIdx k u (consCol hk s v) := by
  funext q
  by_cases hlt : q.val < k
  · rw [spliceIdx_of_lt _ _ (Nat.lt_succ_of_lt hlt), spliceIdx_of_lt _ _ hlt]
    simp [snocRow, hlt]
  · by_cases heq : q.val = k
    · rw [spliceIdx_of_lt _ _ (by omega), spliceIdx_of_ge _ _ (by omega)]
      simp [snocRow, consCol, heq]
    · rw [spliceIdx_of_ge _ _ (by omega), spliceIdx_of_ge _ _ (by omega)]
      simp [consCol, heq]

private lemma restrict_mem_range_mulVecLin {d : ℕ} {n : Fin d → ℕ}
    (X : ((q : Fin d) → Fin (n q)) → K) {k : ℕ} (hk : k < d) (s : Fin (n ⟨k, hk⟩))
    {f : ((q : {q : Fin d // q.val < k + 1}) → Fin (n q.val)) → K}
    (hf : f ∈ LinearMap.range (prefixUnfolding X (k + 1)).mulVecLin) :
    (fun u ↦ f (snocRow hk u s)) ∈ LinearMap.range (prefixUnfolding X k).mulVecLin := by
  classical
  obtain ⟨w, rfl⟩ := hf
  have hcol : ∀ c : (q : {q : Fin d // k ≤ q.val}) → Fin (n q.val),
      (fun u ↦ prefixUnfolding X k u c) ∈ LinearMap.range (prefixUnfolding X k).mulVecLin :=
    fun c ↦ ⟨Pi.single c 1, funext fun u ↦ by simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩
  have hsum : (fun u ↦ (prefixUnfolding X (k + 1)).mulVecLin w (snocRow hk u s)) =
      ∑ v : (q : {q : Fin d // k + 1 ≤ q.val}) → Fin (n q.val),
        w v • (fun u ↦ prefixUnfolding X k u (consCol hk s v)) := by
    funext u
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, prefixUnfolding_apply,
      spliceIdx_snocRow_eq_consCol, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [hsum]
  exact Submodule.sum_mem _ fun v _ ↦ Submodule.smul_mem _ (w v) (hcol (consCol hk s v))

/-- **Holtz–Rohwedder–Schneider minimal TT-rank decomposition existence**: over any field `K` and
for `0 < d`, every nonzero tensor `X` admits an exact tensor-train decomposition whose bond-rank
profile equals its prefix-unfolding rank profile `canonicalTTRank X`. -/
theorem exists_ttDecomposition_canonicalTTRank_of_ne_zero (hd : 0 < d)
    {X : ((q : Fin d) → Fin (n q)) → K} (hX : X ≠ 0) :
    ∃ T : TTDecomposition d n (canonicalTTRank X) K,
      @TTDecomposition.eval d n (canonicalTTRank X) K _
        (neZero_canonicalTTRank_zero_of_ne_zero hX)
        (neZero_canonicalTTRank_last_of_ne_zero hX) T = X := by
  classical
  let r := canonicalTTRank X
  have hr0 : r ⟨0, Nat.zero_lt_succ d⟩ = 1 := canonicalTTRank_zero_of_ne_zero hX
  have hrd : r ⟨d, Nat.lt_succ_self d⟩ = 1 := canonicalTTRank_last_of_ne_zero hX
  have hd0 : d ≠ 0 := Nat.ne_of_gt hd
  let hfin : ∀ k : ℕ, (hk : k ≤ d) →
      Module.finrank K (LinearMap.range (prefixUnfolding X k).mulVecLin) =
        r ⟨k, Nat.lt_succ_of_le hk⟩ :=
    fun k _ ↦ Matrix.finrank_range_mulVecLin (prefixUnfolding X k)
  let bas : ∀ (k : ℕ) (hk : k ≤ d),
      Module.Basis (Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) K
        (LinearMap.range (prefixUnfolding X k).mulVecLin) :=
    fun k hk ↦ Module.finBasisOfFinrankEq K _ (hfin k hk)
  let B : ∀ (k : ℕ) (hk : k ≤ d),
      Fin (r ⟨k, Nat.lt_succ_of_le hk⟩) → ((q : {q : Fin d // q.val < k}) → Fin (n q.val)) → K :=
    fun k hk α ↦
      if hk0 : k = 0 then fun _ ↦ 1
      else if hkd : k = d then fun u ↦ X (fun q ↦ u ⟨q, hkd ▸ q.isLt⟩)
      else (bas k hk α).val
  have hB_mem : ∀ (k : ℕ) (hk : k + 1 ≤ d) (β : Fin (r ⟨k + 1, Nat.lt_succ_of_le hk⟩)),
      B (k + 1) hk β ∈ LinearMap.range (prefixUnfolding X (k + 1)).mulVecLin := by
    intro k hk β
    by_cases hkd : k + 1 = d
    · simp only [B, hkd, hd0, ↓reduceDIte]
      have : IsEmpty {q : Fin d // k + 1 ≤ q.val} := ⟨fun ⟨q, hq⟩ ↦ by have := q.isLt; omega⟩
      refine ⟨fun _ ↦ 1, funext fun u ↦ ?_⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_unique]
      simp only [mul_one, prefixUnfolding_apply]
      congr 1; funext q; exact spliceIdx_of_lt u default (hkd ▸ q.isLt)
    · have hk1_ne : k + 1 ≠ 0 := Nat.succ_ne_zero k
      simp only [B, hk1_ne, hkd, ↓reduceDIte]
      exact (bas (k + 1) hk β).property
  let coeff : ∀ (k : ℕ) (hk : k < d),
      Fin (r ⟨k, Nat.lt_succ_of_le hk.le⟩) → Fin (n ⟨k, hk⟩) →
        Fin (r ⟨k + 1, Nat.lt_succ_of_le hk⟩) → K :=
    fun k hk α s β ↦
      if hk0 : k = 0 then
        have : IsEmpty {q : Fin d // q.val < k} := ⟨fun ⟨_, hq⟩ ↦ by omega⟩
        B (k + 1) hk β (snocRow hk default s)
      else
        (bas k hk.le).repr ⟨fun u ↦ B (k + 1) hk β (snocRow hk u s),
          restrict_mem_range_mulVecLin X hk s (hB_mem k hk β)⟩ α
  have hcoeff : ∀ (k : ℕ) (hk : k < d) (s : Fin (n ⟨k, hk⟩))
      (β : Fin (r ⟨k + 1, Nat.lt_succ_of_le hk⟩))
      (u : (q : {q : Fin d // q.val < k}) → Fin (n q.val)),
      ∑ α : Fin (r ⟨k, Nat.lt_succ_of_le hk.le⟩), B k hk.le α u * coeff k hk α s β =
        B (k + 1) hk β (snocRow hk u s) := by
    intro k hk s β u
    by_cases hk0 : k = 0
    · subst hk0
      have : IsEmpty {q : Fin d // q.val < 0} := ⟨fun ⟨_, hq⟩ ↦ Nat.not_lt_zero _ hq⟩
      have hu : u = default := Subsingleton.elim u default
      simp only [B, coeff, ↓reduceDIte, one_mul, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, hr0, one_smul, hu]
    · have hkd : k ≠ d := Nat.ne_of_lt hk
      simp only [B, coeff, hk0, hkd, ↓reduceDIte]
      let vec : LinearMap.range (prefixUnfolding X k).mulVecLin :=
        ⟨fun u' ↦ B (k + 1) hk β (snocRow hk u' s),
          restrict_mem_range_mulVecLin X hk s (hB_mem k hk β)⟩
      have hsum := congr_fun (congr_arg Subtype.val ((bas k hk.le).sum_repr vec)) u
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, mul_comm] using hsum
  let T : TTDecomposition d n r K := ⟨fun p α s β ↦ coeff p.val p.isLt α s β⟩
  refine ⟨T, funext fun i ↦ ?_⟩
  let z0 : Fin (r ⟨0, Nat.zero_lt_succ d⟩) := ⟨0, by omega⟩
  have hpref : ∀ (k : ℕ) (hk : k ≤ d) (β : Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)),
      T.prefixMat k hk i z0 β = B k hk β (fun q ↦ i q.val) := by
    intro k hk
    induction k with
    | zero =>
      intro β
      have hβ : β = z0 := Fin.ext (by have := β.isLt; omega)
      subst hβ; simp [B]
    | succ k ih =>
      intro β
      have hkle : k ≤ d := Nat.le_of_succ_le hk
      rw [TTDecomposition.prefixMat_succ, Matrix.mul_apply]
      have hstep : (∑ α, T.prefixMat k hkle i z0 α * T.slice ⟨k, hk⟩ (i ⟨k, hk⟩) α β) =
          ∑ α, B k hkle α (fun q ↦ i q.val) * coeff k hk α (i ⟨k, hk⟩) β :=
        Finset.sum_congr rfl fun α _ ↦ by rw [ih hkle α, TTDecomposition.slice_apply]
      rw [hstep, hcoeff k hk (i ⟨k, hk⟩) β (fun q ↦ i q.val)]
      congr 1; funext ⟨q, hq⟩
      by_cases hlt : q.val < k
      · simp [snocRow, hlt]
      · have hqk : q = ⟨k, hk⟩ := Fin.ext (show q.val = k by omega)
        subst hqk; simp [snocRow]
  rw [@TTDecomposition.eval_def d n r K _
    (neZero_canonicalTTRank_zero_of_ne_zero hX) (neZero_canonicalTTRank_last_of_ne_zero hX) T i]
  simpa [B, hd0, z0] using hpref d le_rfl ⟨0, by omega⟩

/-- Typeclass-synthesized variant of `exists_ttDecomposition_canonicalTTRank_of_ne_zero` under
`[NeZero X]`. -/
theorem exists_ttDecomposition_canonicalTTRank (hd : 0 < d)
    (X : ((q : Fin d) → Fin (n q)) → K) [NeZero X] :
    ∃ T : TTDecomposition d n (canonicalTTRank X) K, T.eval = X :=
  exists_ttDecomposition_canonicalTTRank_of_ne_zero hd (NeZero.ne X)

/-- Every nonzero tensor over a field `K` (`0 < d`) admits a TT decomposition with bond ranks
`canonicalTTRank X`. -/
theorem admitsTTWithRanks_canonicalTTRank_of_ne_zero (hd : 0 < d)
    {X : ((q : Fin d) → Fin (n q)) → K} (hX : X ≠ 0) :
    AdmitsTTWithRanks (canonicalTTRank X) X := by
  have : NeZero X := ⟨hX⟩
  rw [admitsTTWithRanks_iff_eval]
  exact ⟨canonicalTTRank_zero_of_ne_zero hX, canonicalTTRank_last_of_ne_zero hX,
    exists_ttDecomposition_canonicalTTRank hd X⟩

/-- Every tensor `X` over a field `K` (`0 < d`) with exact TT-rank profile `r` admits a TT
decomposition of bond-rank profile `r`. -/
theorem admitsTTWithRanks_of_hasTTRank (hd : 0 < d) {r : Fin (d + 1) → ℕ}
    {X : ((q : Fin d) → Fin (n q)) → K} (hX : HasTTRank r X) : AdmitsTTWithRanks r X := by
  have hne : X ≠ 0 := ne_zero_of_hasTTRank hX
  rw [hasTTRank_unique hX (hasTTRank_canonicalTTRank_of_ne_zero hne)]
  exact admitsTTWithRanks_canonicalTTRank_of_ne_zero hd hne

/-- **Pointwise minimality of exact TT-rank**: if `X` has exact TT-rank `r` (`0 < d`), then `r`
is the unique pointwise minimum (`IsLeast`) among all admissible TT bond-rank profiles for `X`. -/
theorem isLeast_admitsTTWithRanks_of_hasTTRank (hd : 0 < d) {r : Fin (d + 1) → ℕ}
    {X : ((q : Fin d) → Fin (n q)) → K} (hX : HasTTRank r X) :
    IsLeast {r' : Fin (d + 1) → ℕ | AdmitsTTWithRanks r' X} r :=
  ⟨admitsTTWithRanks_of_hasTTRank hd hX,
    fun _ hr' k ↦ le_of_hasTTRank_of_admitsTTWithRanks hX hr' k⟩

/-- Equivalence between exact prefix-unfolding rank (`HasTTRank r X`) and being the pointwise
minimum admissible TT bond-rank profile (`IsLeast {r' | AdmitsTTWithRanks r' X} r`) for any
nonzero tensor `X` over a field (`0 < d`). -/
theorem hasTTRank_iff_isLeast_admitsTTWithRanks (hd : 0 < d) {r : Fin (d + 1) → ℕ}
    {X : ((q : Fin d) → Fin (n q)) → K} (hX : X ≠ 0) :
    HasTTRank r X ↔ IsLeast {r' : Fin (d + 1) → ℕ | AdmitsTTWithRanks r' X} r := by
  refine ⟨isLeast_admitsTTWithRanks_of_hasTTRank hd, fun hleast ↦ ?_⟩
  have hcan : HasTTRank (canonicalTTRank X) X := hasTTRank_canonicalTTRank_of_ne_zero hX
  rwa [hleast.unique (isLeast_admitsTTWithRanks_of_hasTTRank hd hcan)]

end MinimalRankOverField

/-! ### 3. Concrete `Fin 2` witness and sharpness at `d = 0` -/

section Witnesses

/-- Concrete `Fin 2` witness verifying `canonicalTTRank = ![1, 2, 1]`, constructive minimal-rank
TT decomposition existence, and `IsLeast` rank minimality on the `2 × 2` identity tensor. -/
theorem exists_canonicalTTRank_identity_fin_two :
    ∃ (X : (Fin 2 → Fin 2) → ℝ) (hX : X ≠ 0), canonicalTTRank X = ![1, 2, 1] ∧
      (∃ T : TTDecomposition 2 (fun _ ↦ 2) (canonicalTTRank X) ℝ,
        @TTDecomposition.eval 2 (fun _ ↦ 2) (canonicalTTRank X) ℝ _
          (neZero_canonicalTTRank_zero_of_ne_zero hX)
          (neZero_canonicalTTRank_last_of_ne_zero hX) T = X) ∧
      IsLeast {r' : Fin 3 → ℕ | AdmitsTTWithRanks r' X} ![1, 2, 1] := by
  let X : (Fin 2 → Fin 2) → ℝ := fun i ↦ if i 0 = i 1 then 1 else 0
  have hmem : HasTTRank ![1, 2, 1] X :=
    mem_lowRankTTManifold_iff.mp mem_lowRankTTManifold_identity_fin_two
  have hX : X ≠ 0 := ne_zero_of_hasTTRank hmem
  have hcan : canonicalTTRank X = ![1, 2, 1] :=
    hasTTRank_unique (hasTTRank_canonicalTTRank_of_ne_zero hX) hmem
  exact ⟨X, hX, hcan, exists_ttDecomposition_canonicalTTRank_of_ne_zero (by decide) hX,
    isLeast_admitsTTWithRanks_of_hasTTRank (by decide) hmem⟩

/-- Sharpness witness for the `0 < d` hypothesis in `admitsTTWithRanks_of_hasTTRank`: on `0`
modes, the nonzero scalar tensor `X = 2` satisfies `HasTTRank (canonicalTTRank X) X` while
admitting no TT decomposition of any bond-rank profile `r` (empty core products evaluate to
`1`). -/
theorem exists_not_admitsTTWithRanks_zero_modes :
    ∃ X : ((q : Fin 0) → Fin 2) → ℝ, X ≠ 0 ∧ HasTTRank (canonicalTTRank X) X ∧
      ∀ r : Fin 1 → ℕ, ¬ AdmitsTTWithRanks r X := by
  let X : ((q : Fin 0) → Fin 2) → ℝ := fun _ ↦ 2
  have hX : X ≠ 0 := fun h ↦ by have h0 := congr_fun h Fin.elim0; norm_num [X] at h0
  refine ⟨X, hX, hasTTRank_canonicalTTRank_of_ne_zero hX, fun r hr ↦ ?_⟩
  obtain ⟨hr0, hrd, T, hT⟩ := (admitsTTWithRanks_def r X).mp hr
  have hval := hT Fin.elim0
  rw [TTDecomposition.prefixMat_zero] at hval
  have hone : (1 : Matrix (Fin (r 0)) (Fin (r 0)) ℝ)
      ⟨0, hr0.symm ▸ Nat.zero_lt_one⟩ ⟨0, hrd.symm ▸ Nat.zero_lt_one⟩ = 1 := by simp
  rw [hone] at hval; norm_num [X] at hval

end Witnesses

end TensorTrain
