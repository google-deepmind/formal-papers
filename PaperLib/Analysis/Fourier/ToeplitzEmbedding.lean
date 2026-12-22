module

public import PaperLib.Analysis.Fourier.ProductTorus
public import PaperLib.Analysis.PositiveDefinite.CaratheodoryToeplitz

/-!
# Multilevel Toeplitz Matrices, Circulant Embedding, and FFT Acceleration

Embedding a finite $N$-point Toeplitz matrix $T_N(\varphi)_{i,j} = \varphi(i - j)$—or a multilevel
Toeplitz (BTTB) matrix $T_n(c)_{i,j} = c(i - j)$ on $(k : \iota) \to \mathrm{Fin}(n_k)$—into a
padded multilevel circulant matrix `Matrix.multiCirculant M a` on $\prod_{k \in \iota}
\mathbb{Z}/M_k\mathbb{Z}$ requires $M_k \ge 2 n_k - 1$ along every axis $k \in \iota$. Under
this padding condition, integer displacements $i_k - j_k \in [-(n_k - 1), n_k - 1]$ decode
unambiguously via `ZMod.signedDisp?` and `ZMod.signedMultiDisp?`; zero-padding the kernel
(`ZMod.toeplitzEmbedKernel`) and vector (`ZMod.zeroPad`) yields exact Toeplitz matvec via
`ZMod.piVarDFT`/`ZMod.piVarIDFT` and 1D `ZMod.dft`/`ZMod.dft.symm`; and real even kernels yield
purely real circulant spectra. Even when $T_N(\varphi)$ is strictly positive definite, a valid
circulant embedding with $M \ge 2 N - 1$ can still have a strictly negative DFT eigenvalue while
retaining exact FFT matvec agreement, witnessed at $N = 3, M = 6$ alongside an anisotropic
$2 \times 2$ BTTB embedded at $3 \times 4$.

## Main declarations

* `ZMod.signedDisp?`, `ZMod.signedDisp?_lt`, `ZMod.signedDisp?_ge`, `ZMod.signedDisp?_none`,
  `ZMod.signedDisp?_zero`, `ZMod.signedDisp?_sub_fin`, `ZMod.signedDisp?_neg`,
  `ZMod.signedDisp?_eq_some_iff`, `ZMod.bijOn_signedDisp?`, `ZMod.card_filter_isSome_signedDisp?`:
  1D signed displacement decoding and exact bijection onto $[-(n - 1), n - 1] \cap \mathbb{Z}$.
* `ZMod.signedMultiDisp?`, `ZMod.signedMultiDisp?_sub_fin`, `ZMod.signedMultiDisp?_neg`:
  multi-axis signed displacement decoding on `(k : ι) → ZMod (M k)`.
* `ZMod.toeplitzEmbedKernel`, `ZMod.toeplitzEmbedKernel1D`, `ZMod.zeroPad`, `ZMod.zeroPad1D`,
  `ZMod.toeplitzEmbedKernel_even`, `ZMod.piVarDFT_toeplitzEmbedKernel_im_eq_zero_of_even`,
  `ZMod.dft_toeplitzEmbedKernel1D_im_eq_zero_of_even`: zero-padded circulant kernels, zero-padded
  vectors, and real even spectral symmetry.
* `Matrix.multiToeplitz`, `Matrix.isSymm_multiToeplitz_of_even`,
  `Matrix.multiToeplitz_finOne_eq_toeplitzMatrix`,
  `Matrix.multiCirculant_toeplitzEmbedKernel_apply`,
  `Matrix.multiCirculant_toeplitzEmbedKernel_mulVec`,
  `Matrix.multiToeplitz_mulVec_eq_piVarIDFT`, `Matrix.multiToeplitz_mulVec_ofReal_eq_piVarIDFT`,
  `Matrix.multiToeplitz_mulVec_ofReal_eq_piVarIDFT_of_even`,
  `Matrix.toeplitzMatrix_mulVec_eq_invDFT`, `Matrix.toeplitzMatrix_mulVec_ofReal_eq_invDFT`:
  multilevel Toeplitz matrices, circulant embedding, and exact FFT matvec identities.
* `ZMod.negSpecToeplitzKernel`, `Matrix.posDef_toeplitzMatrix_negSpecToeplitzKernel`,
  `ZMod.dft_toeplitzEmbedKernel1D_negSpec_three`,
  `Matrix.toeplitzMatrix_negSpecToeplitzKernel_mulVec_fft`, `ZMod.bttbTwoByTwoMod`,
  `ZMod.bttbTwoByTwoKernel`, `ZMod.bttbTwoByTwoInput`,
  `Matrix.multiToeplitz_bttbTwoByTwo_mulVec_fft`: 1D SPD negative-spectrum counterexample and
  anisotropic $2 \times 2$ BTTB embedded at $3 \times 4$.

## References

* Nils Wildt, Wolfgang Nowak, *Fast Karhunen-Loève Expansions via FFT-Accelerated Toeplitz
  Operators*, arXiv:2609.26459 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Matrix ZMod

namespace ZMod

/-! ### Signed Displacement Decoding on `ZMod M` and Product Tori -/

section SignedDisplacement

/-- Decode a cyclic displacement `j : ZMod M` into `[-(n - 1), n - 1]`, mapping `[0, n)` to
`j.val`, `[M - n + 1, M)` to `j.val - M`, and middle indices to `none`. -/
def signedDisp? (n M : ℕ) (j : ZMod M) : Option ℤ :=
  if j.val < n then some (j.val : ℤ)
  else if M - n + 1 ≤ j.val then some ((j.val : ℤ) - (M : ℤ))
  else none

theorem signedDisp?_def (n M : ℕ) : signedDisp? n M = fun j ↦
    if j.val < n then some (j.val : ℤ)
    else if M - n + 1 ≤ j.val then some ((j.val : ℤ) - (M : ℤ)) else none := by rfl

theorem signedDisp?_apply (n M : ℕ) (j : ZMod M) : signedDisp? n M j =
    if j.val < n then some (j.val : ℤ)
    else if M - n + 1 ≤ j.val then some ((j.val : ℤ) - (M : ℤ)) else none := by rfl

/-- Nonnegative displacement branch of `ZMod.signedDisp?`: `j.val < n` decodes to `j.val`. -/
@[simp, grind =] theorem signedDisp?_lt {n M : ℕ} {j : ZMod M} (hj : j.val < n) :
    signedDisp? n M j = some (j.val : ℤ) := by rw [signedDisp?_apply]; split_ifs; rfl

/-- Negative wrap-around branch of `ZMod.signedDisp?` under `2 * n - 1 ≤ M`. -/
@[simp, grind =] theorem signedDisp?_ge {n M : ℕ} (hM : 2 * n - 1 ≤ M) {j : ZMod M}
    (hj : M - n + 1 ≤ j.val) : signedDisp? n M j = some ((j.val : ℤ) - (M : ℤ)) := by
  have hnot : ¬ j.val < n := by omega
  rw [signedDisp?_apply]; split_ifs; rfl

/-- Dead-zone branch of `ZMod.signedDisp?`: `n ≤ j.val ≤ M - n` decodes to `none`. -/
@[simp, grind =] theorem signedDisp?_none {n M : ℕ} {j : ZMod M} (hj₁ : n ≤ j.val)
    (hj₂ : j.val ≤ M - n) : signedDisp? n M j = none := by
  have hnot₁ : ¬ j.val < n := Nat.not_lt.mpr hj₁
  have hnot₂ : ¬ M - n + 1 ≤ j.val := by omega
  rw [signedDisp?_apply]; split_ifs; rfl

/-- Zero displacement decodes to `some 0` whenever `0 < n`. -/
theorem signedDisp?_zero {n M : ℕ} (hn : 0 < n) : signedDisp? n M 0 = some 0 := by
  simpa using signedDisp?_lt (j := (0 : ZMod M)) (by simpa using hn)

/-- Exact negation law for `ZMod.signedDisp?` under `2 * n - 1 ≤ M` and `[NeZero M]`. -/
theorem signedDisp?_neg {n M : ℕ} [NeZero M] (hM : 2 * n - 1 ≤ M) (j : ZMod M) :
    signedDisp? n M (-j) = (signedDisp? n M j).map (-·) := by
  by_cases hn : n = 0
  · subst hn; have hlt := ZMod.val_lt j; have hnlt := ZMod.val_lt (-j)
    rw [signedDisp?_none (Nat.zero_le _) (by omega),
      signedDisp?_none (Nat.zero_le _) (by omega)]; rfl
  · by_cases hj0 : j = 0
    · subst hj0; rw [neg_zero, signedDisp?_zero (Nat.pos_of_ne_zero hn)]; rfl
    · have hj_lt := ZMod.val_lt j
      have hj_pos : 0 < j.val :=
        Nat.pos_of_ne_zero fun h ↦ hj0 (ZMod.val_injective M (by simpa using h))
      have hneg_val : (-j).val = M - j.val := by rw [ZMod.neg_val]; split_ifs; rfl
      by_cases h1 : j.val < n
      · rw [signedDisp?_lt h1, signedDisp?_ge hM (by omega)]
        simp only [Option.map_some, hneg_val, Option.some.injEq]; omega
      · by_cases h2 : M - n + 1 ≤ j.val
        · rw [signedDisp?_ge hM h2, signedDisp?_lt (by omega)]
          simp only [Option.map_some, hneg_val, Option.some.injEq]; omega
        · rw [signedDisp?_none (by omega) (by omega),
            signedDisp?_none (by omega) (by omega)]; rfl

/-- Difference of two `Fin n` indices cast to `ZMod M` decodes to their integer difference. -/
@[simp, grind =]
theorem signedDisp?_sub_fin {n M : ℕ} [NeZero M] (hM : 2 * n - 1 ≤ M) (i j : Fin n) :
    signedDisp? n M ((i.val : ZMod M) - (j.val : ZMod M)) =
      some ((i.val : ℤ) - (j.val : ℤ)) := by
  have hnM : n ≤ M := by have := i.isLt; omega
  have hle (a b : Fin n) (hab : b.val ≤ a.val) :
      signedDisp? n M ((a.val : ZMod M) - (b.val : ZMod M)) =
        some ((a.val : ℤ) - (b.val : ℤ)) := by
    have ha : (a.val : ZMod M).val = a.val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le a.isLt hnM)]
    have hb : (b.val : ZMod M).val = b.val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le b.isLt hnM)]
    have hval : ((a.val : ZMod M) - (b.val : ZMod M)).val = a.val - b.val := by
      rw [ZMod.val_sub (by omega), ha, hb]
    rw [signedDisp?_lt (by omega), hval]; congr 1; omega
  rcases le_total j.val i.val with hij | hij
  · exact hle i j hij
  · rw [← neg_sub (j.val : ZMod M) (i.val : ZMod M), signedDisp?_neg hM, hle j i hij]
    simp only [Option.map_some, neg_sub]

/-- `signedDisp? n M j = some k` iff `k ∈ Set.Icc (-(n - 1 : ℤ)) (n - 1 : ℤ)` and
`(k : ZMod M) = j`. -/
theorem signedDisp?_eq_some_iff {n M : ℕ} [NeZero M] (hM : 2 * n - 1 ≤ M)
    (j : ZMod M) (k : ℤ) :
    signedDisp? n M j = some k ↔ k ∈ Set.Icc (-(n - 1 : ℤ)) (n - 1 : ℤ) ∧ (k : ZMod M) = j := by
  constructor
  · intro hk
    by_cases h1 : j.val < n
    · rw [signedDisp?_lt h1] at hk; obtain ⟨rfl⟩ := Option.some.inj hk
      exact ⟨⟨by omega, by omega⟩, by exact_mod_cast ZMod.natCast_zmod_val j⟩
    · by_cases h2 : M - n + 1 ≤ j.val
      · rw [signedDisp?_ge hM h2] at hk; obtain ⟨rfl⟩ := Option.some.inj hk
        have hjlt := ZMod.val_lt j; refine ⟨⟨by omega, by omega⟩, ?_⟩
        push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_self, sub_zero]
      · rw [signedDisp?_none (by omega) (by omega)] at hk; cases hk
  · rintro ⟨⟨hk1, hk2⟩, rfl⟩
    have hnM : n ≤ M := by omega
    by_cases hk0 : 0 ≤ k
    · lift k to ℕ using hk0
      have hval : (k : ZMod M).val = k := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le (by omega) hnM)]
      exact_mod_cast (signedDisp?_lt (M := M) (by rw [hval]; omega)).trans (by rw [hval])
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k by omega)
      have hval : (m : ZMod M).val = m := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le (by omega) hnM)]
      have hcast : (k : ZMod M) = -(m : ZMod M) := by
        rw [show k = -(m : ℤ) by omega, Int.cast_neg, Int.cast_natCast]
      rw [hcast, signedDisp?_neg hM, signedDisp?_lt (by rw [hval]; omega), hval]
      simp only [Option.map_some, Option.some.injEq]; omega

/-- Any integer `k ∈ Set.Icc (-(n - 1 : ℤ)) (n - 1 : ℤ)` cast to `ZMod M` decodes to `some k`. -/
theorem signedDisp?_intCast {n M : ℕ} [NeZero M] (hM : 2 * n - 1 ≤ M)
    {k : ℤ} (hk : k ∈ Set.Icc (-(n - 1 : ℤ)) (n - 1 : ℤ)) :
    signedDisp? n M (k : ZMod M) = some k :=
  (signedDisp?_eq_some_iff hM (k : ZMod M) k).mpr ⟨hk, rfl⟩

/-- `signedDisp? n M` bijects `{j : ZMod M | (signedDisp? n M j).isSome}` onto
`Set.Icc (-(n - 1 : ℤ)) (n - 1 : ℤ)`. -/
theorem bijOn_signedDisp? {n M : ℕ} [NeZero M] (hM : 2 * n - 1 ≤ M) :
    Set.BijOn (fun j : ZMod M ↦ (signedDisp? n M j).getD 0)
      {j : ZMod M | (signedDisp? n M j).isSome} (Set.Icc (-(n - 1 : ℤ)) (n - 1 : ℤ)) := by
  refine Set.InvOn.bijOn (f' := (Int.cast : ℤ → ZMod M)) ?_ ?_ ?_
  · constructor
    · intro j hj; obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hj
      dsimp only; rw [hk, Option.getD_some]; exact ((signedDisp?_eq_some_iff hM j k).mp hk).2
    · intro k hk; dsimp only; rw [signedDisp?_intCast hM hk, Option.getD_some]
  · intro j hj; obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hj
    dsimp only; rw [hk, Option.getD_some]; exact ((signedDisp?_eq_some_iff hM j k).mp hk).1
  · intro k hk; rw [Set.mem_ofPred_eq, signedDisp?_intCast hM hk, Option.isSome_some]

/-- Exactly `2 * n - 1` indices in `ZMod M` have `(signedDisp? n M j).isSome`. -/
theorem card_filter_isSome_signedDisp? (n M : ℕ) [NeZero M] (hM : 2 * n - 1 ≤ M) :
    (Finset.univ.filter fun j : ZMod M ↦ (signedDisp? n M j).isSome).card = 2 * n - 1 := by
  have hbij : (Finset.univ.filter fun j : ZMod M ↦ (signedDisp? n M j).isSome).card =
      (Finset.Icc (-(n - 1 : ℤ)) (n - 1 : ℤ)).card := by
    refine Finset.card_bij (fun j _ ↦ (signedDisp? n M j).getD 0) ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_Icc.mpr ((bijOn_signedDisp? hM).mapsTo (Finset.mem_filter.mp hj).2)
    · intro j₁ hj₁ j₂ hj₂ heq; exact (bijOn_signedDisp? hM).injOn
        (Finset.mem_filter.mp hj₁).2 (Finset.mem_filter.mp hj₂).2 heq
    · intro k hk; obtain ⟨j, hj, rfl⟩ := (bijOn_signedDisp? hM).surjOn (Finset.mem_Icc.mp hk)
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
  rw [hbij, Int.card_Icc]; omega

/-- Multi-axis signed displacement decoding on `(k : ι) → ZMod (M k)`. -/
noncomputable def signedMultiDisp? {ι : Type*} (n M : ι → ℕ) (j : (k : ι) → ZMod (M k)) :
    Option (ι → ℤ) := by
  classical
  exact if ∀ k, (signedDisp? (n k) (M k) (j k)).isSome then
    some fun k ↦ (signedDisp? (n k) (M k) (j k)).getD 0
  else none

theorem signedMultiDisp?_apply {ι : Type*} (n M : ι → ℕ) (j : (k : ι) → ZMod (M k))
    [Decidable (∀ k, (signedDisp? (n k) (M k) (j k)).isSome)] :
    signedMultiDisp? n M j =
      if ∀ k, (signedDisp? (n k) (M k) (j k)).isSome then
        some fun k ↦ (signedDisp? (n k) (M k) (j k)).getD 0
      else none := by
  classical
  dsimp [signedMultiDisp?]; split_ifs <;> rfl

/-- `signedMultiDisp? n M j = some z` iff every axis `j k` decodes to `some (z k)`. -/
theorem signedMultiDisp?_eq_some_iff {ι : Type*} {n M : ι → ℕ} {j : (k : ι) → ZMod (M k)}
    {z : ι → ℤ} :
    signedMultiDisp? n M j = some z ↔ ∀ k, signedDisp? (n k) (M k) (j k) = some (z k) := by
  classical
  rw [signedMultiDisp?_apply]
  constructor
  · intro h k; split_ifs at h with hall
    obtain ⟨rfl⟩ := Option.some.inj h
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hall k); simp [hw]
  · intro h
    have hall : ∀ k, (signedDisp? (n k) (M k) (j k)).isSome := fun k ↦ by
      rw [h k]; exact Option.isSome_some
    split_ifs; congr 1; ext k; rw [h k, Option.getD_some]

/-- `signedMultiDisp? n M j = none` iff some axis `j k` decodes to `none`. -/
theorem signedMultiDisp?_eq_none_iff {ι : Type*} {n M : ι → ℕ} {j : (k : ι) → ZMod (M k)} :
    signedMultiDisp? n M j = none ↔ ∃ k, signedDisp? (n k) (M k) (j k) = none := by
  classical
  rw [signedMultiDisp?_apply]
  constructor
  · intro h; by_contra hnot; push Not at hnot
    have hall : ∀ k, (signedDisp? (n k) (M k) (j k)).isSome := fun k ↦
      Option.ne_none_iff_isSome.mp (hnot k)
    simp [hall] at h
  · rintro ⟨k, hk⟩
    have hnot : ¬ ∀ i, (signedDisp? (n i) (M i) (j i)).isSome := fun hall ↦ by
      have := hall k; simp [hk] at this
    split_ifs; rfl

/-- `(signedMultiDisp? n M j).isSome` iff `(signedDisp? (n k) (M k) (j k)).isSome` for all `k`. -/
theorem signedMultiDisp?_isSome_iff {ι : Type*} {n M : ι → ℕ} {j : (k : ι) → ZMod (M k)} :
    (signedMultiDisp? n M j).isSome ↔ ∀ k, (signedDisp? (n k) (M k) (j k)).isSome := by
  classical
  rw [signedMultiDisp?_apply]; split_ifs with h <;> simp [h]

/-- Multi-axis difference of `(k : ι) → Fin (n k)` vectors decodes to their integer difference. -/
@[simp] theorem signedMultiDisp?_sub_fin {ι : Type*} {n M : ι → ℕ} [∀ k, NeZero (M k)]
    (hM : ∀ k, 2 * n k - 1 ≤ M k) (i j : (k : ι) → Fin (n k)) :
    signedMultiDisp? n M (fun k ↦ ((i k).val : ZMod (M k)) - ((j k).val : ZMod (M k))) =
      some (fun k ↦ ((i k).val : ℤ) - ((j k).val : ℤ)) :=
  signedMultiDisp?_eq_some_iff.mpr fun k ↦ signedDisp?_sub_fin (hM k) (i k) (j k)

/-- Exact negation law for `ZMod.signedMultiDisp?`. -/
theorem signedMultiDisp?_neg {ι : Type*} {n M : ι → ℕ} [∀ k, NeZero (M k)]
    (hM : ∀ k, 2 * n k - 1 ≤ M k) (j : (k : ι) → ZMod (M k)) :
    signedMultiDisp? n M (-j) = (signedMultiDisp? n M j).map (-·) := by
  cases h : signedMultiDisp? n M j with
  | none =>
    obtain ⟨k, hk⟩ := signedMultiDisp?_eq_none_iff.mp h
    refine signedMultiDisp?_eq_none_iff.mpr ⟨k, ?_⟩
    rw [Pi.neg_apply, signedDisp?_neg (hM k), hk, Option.map_none]
  | some z =>
    have hz := signedMultiDisp?_eq_some_iff.mp h
    refine signedMultiDisp?_eq_some_iff.mpr fun k ↦ ?_
    rw [Pi.neg_apply, signedDisp?_neg (hM k), hz k]; rfl

end SignedDisplacement

/-! ### Padded Circulant Kernels, Zero-Padding, and Real Even Symmetry -/

section EmbeddingAndPadding

/-- Zero-padded multilevel circulant embedding kernel on `(k : ι) → ZMod (M k)`. -/
noncomputable def toeplitzEmbedKernel {ι R : Type*} [Zero R] (n M : ι → ℕ) (c : (ι → ℤ) → R)
    (j : (k : ι) → ZMod (M k)) : R := (signedMultiDisp? n M j).elim 0 c

theorem toeplitzEmbedKernel_def {ι R : Type*} [Zero R] (n M : ι → ℕ) (c : (ι → ℤ) → R) :
    toeplitzEmbedKernel n M c = fun j ↦ (signedMultiDisp? n M j).elim 0 c := by rfl

@[simp, grind =] theorem toeplitzEmbedKernel_apply {ι R : Type*} [Zero R] (n M : ι → ℕ)
    (c : (ι → ℤ) → R) (j : (k : ι) → ZMod (M k)) :
    toeplitzEmbedKernel n M c j = (signedMultiDisp? n M j).elim 0 c := by rfl

/-- Postcomposing `c` with a zero-preserving map `f` commutes with `ZMod.toeplitzEmbedKernel`. -/
theorem toeplitzEmbedKernel_comp {ι R S : Type*} [Zero R] [Zero S] {f : R → S} (hf : f 0 = 0)
    (n M : ι → ℕ) (c : (ι → ℤ) → R) (j : (k : ι) → ZMod (M k)) :
    toeplitzEmbedKernel n M (f ∘ c) j = f (toeplitzEmbedKernel n M c j) := by
  rw [toeplitzEmbedKernel_apply, toeplitzEmbedKernel_apply]
  cases signedMultiDisp? n M j <;> simp [hf]

/-- Evaluation of `ZMod.toeplitzEmbedKernel` on coordinatewise differences of `Fin (n k)`. -/
theorem toeplitzEmbedKernel_sub_fin {ι R : Type*} [Zero R] {n M : ι → ℕ} [∀ k, NeZero (M k)]
    (hM : ∀ k, 2 * n k - 1 ≤ M k) (c : (ι → ℤ) → R) (i j : (k : ι) → Fin (n k)) :
    toeplitzEmbedKernel n M c (fun k ↦ ((i k).val : ZMod (M k)) - ((j k).val : ZMod (M k))) =
      c (fun k ↦ ((i k).val : ℤ) - ((j k).val : ℤ)) := by
  rw [toeplitzEmbedKernel_apply, signedMultiDisp?_sub_fin hM, Option.elim_some]

/-- Evenness of `c` transfers to evenness of `ZMod.toeplitzEmbedKernel n M c`. -/
theorem toeplitzEmbedKernel_even {ι R : Type*} [Zero R] {n M : ι → ℕ} [∀ k, NeZero (M k)]
    (hM : ∀ k, 2 * n k - 1 ≤ M k) {c : (ι → ℤ) → R} (hc : Function.Even c) :
    Function.Even (toeplitzEmbedKernel n M c) := by
  intro j; rw [toeplitzEmbedKernel_apply, toeplitzEmbedKernel_apply, signedMultiDisp?_neg hM]
  cases signedMultiDisp? n M j with
  | none => rfl
  | some z => simp [hc z]

/-- Every `ZMod.piVarDFT` mode of the circulant embedding of an even real kernel `c` has zero
imaginary part. -/
theorem piVarDFT_toeplitzEmbedKernel_im_eq_zero_of_even {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n M : ι → ℕ} [∀ k, NeZero (M k)] (hM : ∀ k, 2 * n k - 1 ≤ M k) {c : (ι → ℤ) → ℝ}
    (hc : Function.Even c) (m : (k : ι) → ZMod (M k)) :
    (piVarDFT M (fun s ↦ (toeplitzEmbedKernel (R := ℝ) n M c s : ℂ)) m).im = 0 :=
  piVarDFT_ofReal_im_eq_zero_of_even M (toeplitzEmbedKernel_even hM hc) m

/-- For an even real kernel `c`, `ZMod.piVarDFT` of its circulant embedding equals the real cast
of its real part. -/
theorem piVarDFT_toeplitzEmbedKernel_eq_ofReal_re_of_even {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n M : ι → ℕ} [∀ k, NeZero (M k)] (hM : ∀ k, 2 * n k - 1 ≤ M k) {c : (ι → ℤ) → ℝ}
    (hc : Function.Even c) (m : (k : ι) → ZMod (M k)) :
    piVarDFT M (fun s ↦ (toeplitzEmbedKernel (R := ℝ) n M c s : ℂ)) m =
      ((piVarDFT M (fun s ↦ (toeplitzEmbedKernel (R := ℝ) n M c s : ℂ)) m).re : ℂ) :=
  piVarDFT_ofReal_eq_ofReal_re_of_even M (toeplitzEmbedKernel_even hM hc) m

/-- One-dimensional zero-padded circulant embedding kernel on `ZMod M`. -/
def toeplitzEmbedKernel1D {R : Type*} [Zero R] (n M : ℕ) (φ : ℤ → R) (j : ZMod M) : R :=
  (signedDisp? n M j).elim 0 φ

theorem toeplitzEmbedKernel1D_def {R : Type*} [Zero R] (n M : ℕ) (φ : ℤ → R) :
    toeplitzEmbedKernel1D n M φ = fun j ↦ (signedDisp? n M j).elim 0 φ := by rfl

@[simp, grind =] theorem toeplitzEmbedKernel1D_apply {R : Type*} [Zero R] (n M : ℕ)
    (φ : ℤ → R) (j : ZMod M) : toeplitzEmbedKernel1D n M φ j = (signedDisp? n M j).elim 0 φ := by
  rfl

/-- Postcomposing `φ` with a zero-preserving map `f` commutes with `ZMod.toeplitzEmbedKernel1D`. -/
theorem toeplitzEmbedKernel1D_comp {R S : Type*} [Zero R] [Zero S] {f : R → S} (hf : f 0 = 0)
    (n M : ℕ) (φ : ℤ → R) (j : ZMod M) :
    toeplitzEmbedKernel1D n M (f ∘ φ) j = f (toeplitzEmbedKernel1D n M φ j) := by
  rw [toeplitzEmbedKernel1D_apply, toeplitzEmbedKernel1D_apply]
  cases signedDisp? n M j <;> simp [hf]

/-- Evaluation of `ZMod.toeplitzEmbedKernel1D` at `(i.val : ZMod M) - (j.val : ZMod M)`. -/
theorem toeplitzEmbedKernel1D_sub_fin {R : Type*} [Zero R] {n M : ℕ} [NeZero M]
    (hM : 2 * n - 1 ≤ M) (φ : ℤ → R) (i j : Fin n) :
    toeplitzEmbedKernel1D n M φ ((i.val : ZMod M) - (j.val : ZMod M)) =
      φ ((i.val : ℤ) - (j.val : ℤ)) := by
  rw [toeplitzEmbedKernel1D_apply, signedDisp?_sub_fin hM, Option.elim_some]

/-- Evenness of `φ` transfers to evenness of `ZMod.toeplitzEmbedKernel1D n M φ`. -/
theorem toeplitzEmbedKernel1D_even {R : Type*} [Zero R] {n M : ℕ} [NeZero M] (hM : 2 * n - 1 ≤ M)
    {φ : ℤ → R} (hφ : Function.Even φ) : Function.Even (toeplitzEmbedKernel1D n M φ) := by
  intro j; rw [toeplitzEmbedKernel1D_apply, toeplitzEmbedKernel1D_apply, signedDisp?_neg hM]
  cases signedDisp? n M j with
  | none => rfl
  | some k => simp [hφ k]

/-- Every 1D `ZMod.dft` mode of the circulant embedding of an even real kernel `φ` has vanishing
imaginary part. -/
theorem dft_toeplitzEmbedKernel1D_im_eq_zero_of_even {n M : ℕ} [NeZero M] (hM : 2 * n - 1 ≤ M)
    {φ : ℤ → ℝ} (hφ : Function.Even φ) (m : ZMod M) :
    (𝓕 (fun j ↦ (toeplitzEmbedKernel1D (R := ℝ) n M φ j : ℂ)) m).im = 0 := by
  have hev : Function.Even (fun j ↦ (toeplitzEmbedKernel1D (R := ℝ) n M φ j : ℂ)) := fun j ↦ by
    dsimp only; rw [toeplitzEmbedKernel1D_even hM hφ j]
  have hstar : star (𝓕 (fun j ↦ (toeplitzEmbedKernel1D (R := ℝ) n M φ j : ℂ)) m) =
      𝓕 (fun j ↦ (toeplitzEmbedKernel1D (R := ℝ) n M φ j : ℂ)) (-m) := by
    rw [dft_apply, dft_apply, star_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_eq_mul, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal,
      ← Complex.star_def, RCLike.star_def, ← AddChar.inv_apply_eq_conj, ← AddChar.map_neg_eq_inv,
      neg_neg, mul_neg, neg_neg]
  have him := congrArg Complex.im (hstar.trans (ZMod.dft_even_iff.mpr hev m))
  rw [Complex.star_def, Complex.conj_im] at him; linarith

/-- For an even real kernel `φ`, every 1D `ZMod.dft` mode of its circulant embedding equals the
complex cast of its real part. -/
theorem dft_toeplitzEmbedKernel1D_eq_ofReal_re_of_even {n M : ℕ} [NeZero M] (hM : 2 * n - 1 ≤ M)
    {φ : ℤ → ℝ} (hφ : Function.Even φ) (m : ZMod M) :
    𝓕 (fun j ↦ (toeplitzEmbedKernel1D (R := ℝ) n M φ j : ℂ)) m =
      ((𝓕 (fun j ↦ (toeplitzEmbedKernel1D (R := ℝ) n M φ j : ℂ)) m).re : ℂ) :=
  Complex.ext rfl (dft_toeplitzEmbedKernel1D_im_eq_zero_of_even hM hφ m)

/-- Multi-axis zero-padding of `v : ((k : ι) → Fin (n k)) → R` onto `(k : ι) → ZMod (M k)`. -/
noncomputable def zeroPad {ι R : Type*} [Zero R] (n M : ι → ℕ)
    (v : ((k : ι) → Fin (n k)) → R) (j : (k : ι) → ZMod (M k)) : R := by
  classical
  exact if h : ∀ k, (j k).val < n k then v (fun k ↦ ⟨(j k).val, h k⟩) else 0

theorem zeroPad_def {ι R : Type*} [Zero R] (n M : ι → ℕ) (v : ((k : ι) → Fin (n k)) → R)
    [∀ j : (k : ι) → ZMod (M k), Decidable (∀ k, (j k).val < n k)] :
    zeroPad n M v = fun j ↦
      if h : ∀ k, (j k).val < n k then v (fun k ↦ ⟨(j k).val, h k⟩) else 0 := by
  classical
  ext j; dsimp [zeroPad]; split_ifs <;> rfl

theorem zeroPad_apply {ι R : Type*} [Zero R] (n M : ι → ℕ) (v : ((k : ι) → Fin (n k)) → R)
    (j : (k : ι) → ZMod (M k)) [Decidable (∀ k, (j k).val < n k)] :
    zeroPad n M v j =
      if h : ∀ k, (j k).val < n k then v (fun k ↦ ⟨(j k).val, h k⟩) else 0 := by
  classical
  dsimp [zeroPad]; split_ifs <;> rfl

@[simp, grind =] theorem zeroPad_of_lt {ι R : Type*} [Zero R] (n M : ι → ℕ)
    (v : ((k : ι) → Fin (n k)) → R) {j : (k : ι) → ZMod (M k)} (hj : ∀ k, (j k).val < n k) :
    zeroPad n M v j = v (fun k ↦ ⟨(j k).val, hj k⟩) := by
  classical
  dsimp [zeroPad]; split_ifs; rfl

@[simp, grind =] theorem zeroPad_of_not_lt {ι R : Type*} [Zero R] (n M : ι → ℕ)
    (v : ((k : ι) → Fin (n k)) → R) {j : (k : ι) → ZMod (M k)} (hj : ¬ ∀ k, (j k).val < n k) :
    zeroPad n M v j = 0 := by
  classical
  dsimp [zeroPad]; split_ifs; rfl

/-- Evaluating `ZMod.zeroPad` on embedded `Fin (n k)` coordinates recovers `v i`. -/
theorem zeroPad_natCast_fin {ι R : Type*} [Zero R] {n M : ι → ℕ} (hM : ∀ k, n k ≤ M k)
    (v : ((k : ι) → Fin (n k)) → R) (i : (k : ι) → Fin (n k)) :
    zeroPad n M v (fun k ↦ ((i k).val : ZMod (M k))) = v i := by
  have hlt : ∀ k, (((i k).val : ZMod (M k))).val < n k := fun k ↦ by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le (i k).isLt (hM k))]; exact (i k).isLt
  rw [zeroPad_of_lt n M v hlt]; congr 1; ext k; dsimp only
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le (i k).isLt (hM k))]

/-- Postcomposing `v` with a zero-preserving map `f` commutes with `ZMod.zeroPad`. -/
theorem zeroPad_comp {ι R S : Type*} [Zero R] [Zero S] {f : R → S} (hf : f 0 = 0)
    (n M : ι → ℕ) (v : ((k : ι) → Fin (n k)) → R) (j : (k : ι) → ZMod (M k)) :
    zeroPad n M (f ∘ v) j = f (zeroPad n M v j) := by
  classical
  by_cases hj : ∀ k, (j k).val < n k
  · simp [zeroPad_of_lt, hj]
  · simp [zeroPad_of_not_lt, hj, hf]

/-- One-dimensional zero-padding of `v : Fin n → R` onto `ZMod M`. -/
def zeroPad1D {R : Type*} [Zero R] (n M : ℕ) (v : Fin n → R) (j : ZMod M) : R :=
  if h : j.val < n then v ⟨j.val, h⟩ else 0

theorem zeroPad1D_def {R : Type*} [Zero R] (n M : ℕ) (v : Fin n → R) :
    zeroPad1D n M v = fun j ↦ if h : j.val < n then v ⟨j.val, h⟩ else 0 := by rfl

theorem zeroPad1D_apply {R : Type*} [Zero R] (n M : ℕ) (v : Fin n → R) (j : ZMod M) :
    zeroPad1D n M v j = if h : j.val < n then v ⟨j.val, h⟩ else 0 := by rfl

@[simp, grind =] theorem zeroPad1D_of_lt {R : Type*} [Zero R] (n M : ℕ) (v : Fin n → R)
    {j : ZMod M} (hj : j.val < n) : zeroPad1D n M v j = v ⟨j.val, hj⟩ := by
  dsimp [zeroPad1D]; split_ifs; rfl

@[simp, grind =] theorem zeroPad1D_of_not_lt {R : Type*} [Zero R] (n M : ℕ) (v : Fin n → R)
    {j : ZMod M} (hj : ¬ j.val < n) : zeroPad1D n M v j = 0 := by
  dsimp [zeroPad1D]; split_ifs; rfl

/-- Evaluating `ZMod.zeroPad1D` on `(i.val : ZMod M)` recovers `v i` when `n ≤ M`. -/
theorem zeroPad1D_natCast_fin {R : Type*} [Zero R] {n M : ℕ} (hM : n ≤ M)
    (v : Fin n → R) (i : Fin n) : zeroPad1D n M v (i.val : ZMod M) = v i := by
  have hlt : (i.val : ZMod M).val < n := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le i.isLt hM)]; exact i.isLt
  rw [zeroPad1D_of_lt n M v hlt]
  exact congrArg v (Fin.ext (by
    dsimp; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le i.isLt hM)]))

/-- Postcomposing `v` with a zero-preserving map `f` commutes with `ZMod.zeroPad1D`. -/
theorem zeroPad1D_comp {R S : Type*} [Zero R] [Zero S] {f : R → S} (hf : f 0 = 0)
    (n M : ℕ) (v : Fin n → R) (j : ZMod M) :
    zeroPad1D n M (f ∘ v) j = f (zeroPad1D n M v j) := by
  by_cases hj : j.val < n
  · simp [zeroPad1D_of_lt, hj]
  · simp [zeroPad1D_of_not_lt, hj, hf]

end EmbeddingAndPadding

end ZMod

/-! ### Multilevel Toeplitz Matrices and Exact FFT Matrix-Vector Multiplication -/

namespace Matrix

section MultiToeplitz

/-- Multilevel Toeplitz (BTTB) matrix generated by `c : (ι → ℤ) → R` on `(k : ι) → Fin (n k)`. -/
def multiToeplitz {ι R : Type*} (n : ι → ℕ) (c : (ι → ℤ) → R) :
    Matrix ((k : ι) → Fin (n k)) ((k : ι) → Fin (n k)) R :=
  Matrix.of fun i j ↦ c (fun k ↦ (i k : ℤ) - (j k : ℤ))

theorem multiToeplitz_def {ι R : Type*} (n : ι → ℕ) (c : (ι → ℤ) → R) :
    multiToeplitz n c = Matrix.of fun i j ↦ c (fun k ↦ (i k : ℤ) - (j k : ℤ)) := by rfl

@[simp, grind =] theorem multiToeplitz_apply {ι R : Type*} (n : ι → ℕ) (c : (ι → ℤ) → R)
    (i j : (k : ι) → Fin (n k)) :
    multiToeplitz n c i j = c (fun k ↦ (i k : ℤ) - (j k : ℤ)) := by rfl

/-- Translation invariance of `Matrix.multiToeplitz`. -/
theorem multiToeplitz_apply_eq_of_sub_eq {ι R : Type*} {n : ι → ℕ} (c : (ι → ℤ) → R)
    {i₁ j₁ i₂ j₂ : (k : ι) → Fin (n k)}
    (h : ∀ k, (i₁ k : ℤ) - (j₁ k : ℤ) = (i₂ k : ℤ) - (j₂ k : ℤ)) :
    multiToeplitz n c i₁ j₁ = multiToeplitz n c i₂ j₂ := by
  simp only [multiToeplitz_apply]; exact congrArg c (funext h)

/-- Transpose of a multilevel Toeplitz matrix negates the displacement argument. -/
theorem transpose_multiToeplitz {ι R : Type*} (n : ι → ℕ) (c : (ι → ℤ) → R) :
    (multiToeplitz n c)ᵀ = multiToeplitz n (fun z ↦ c (-z)) := by
  ext i j; simp only [Matrix.transpose_apply, multiToeplitz_apply]; congr 1; ext k; simp

/-- Conjugate transpose of a multilevel Toeplitz matrix over a starred scalar type. -/
theorem conjTranspose_multiToeplitz {ι R : Type*} [Star R] (n : ι → ℕ) (c : (ι → ℤ) → R) :
    (multiToeplitz n c)ᴴ = multiToeplitz n (fun z ↦ star (c (-z))) := by
  ext i j; simp only [Matrix.conjTranspose_apply, multiToeplitz_apply]
  exact congrArg (fun z ↦ star (c z)) (funext fun k ↦ by simp)

/-- Every multilevel Toeplitz matrix with an even kernel `c (-z) = c z` is symmetric. -/
theorem isSymm_multiToeplitz_of_even {ι R : Type*} {n : ι → ℕ} {c : (ι → ℤ) → R}
    (hc : Function.Even c) : (multiToeplitz n c).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, multiToeplitz_apply]
  rw [← hc (fun k ↦ (i k : ℤ) - (j k : ℤ))]
  exact congrArg c (funext fun k ↦ by simp)

/-- One-axis `Fin 1` multilevel Toeplitz matrices agree with `TauCeti.toeplitzMatrix`. -/
theorem multiToeplitz_finOne_eq_toeplitzMatrix {R : Type*} (n : ℕ) (φ : ℤ → R) :
    (multiToeplitz (fun _ : Fin 1 ↦ n) (fun z ↦ φ (z 0))).submatrix
        (fun i _ ↦ i) (fun j _ ↦ j) = TauCeti.toeplitzMatrix n φ := by
  ext i j; simp [TauCeti.toeplitzMatrix_apply]

end MultiToeplitz

section CirculantEmbedding

/-- Leading $\prod_{k \in \iota} n_k$ principal block of `Matrix.multiCirculant M
(ZMod.toeplitzEmbedKernel n M c)` equals `multiToeplitz n c`. -/
theorem multiCirculant_toeplitzEmbedKernel_apply {ι R : Type*} [Zero R] {n M : ι → ℕ}
    [∀ k, NeZero (M k)] (hM : ∀ k, 2 * n k - 1 ≤ M k) (c : (ι → ℤ) → R)
    (i j : (k : ι) → Fin (n k)) :
    multiCirculant M (ZMod.toeplitzEmbedKernel n M c)
        (fun k ↦ ((i k).val : ZMod (M k))) (fun k ↦ ((j k).val : ZMod (M k))) =
      multiToeplitz n c i j := by
  rw [multiCirculant_apply]; exact ZMod.toeplitzEmbedKernel_sub_fin hM c i j

/-- Matrix-level submatrix formulation of `Matrix.multiCirculant_toeplitzEmbedKernel_apply`. -/
theorem multiCirculant_toeplitzEmbedKernel_submatrix {ι R : Type*} [Zero R] {n M : ι → ℕ}
    [∀ k, NeZero (M k)] (hM : ∀ k, 2 * n k - 1 ≤ M k) (c : (ι → ℤ) → R) :
    (multiCirculant M (ZMod.toeplitzEmbedKernel n M c)).submatrix
        (fun (i : (k : ι) → Fin (n k)) k ↦ ((i k).val : ZMod (M k)))
        (fun (j : (k : ι) → Fin (n k)) k ↦ ((j k).val : ZMod (M k))) =
      multiToeplitz n c := by
  ext i j; exact multiCirculant_toeplitzEmbedKernel_apply hM c i j

/-- Restricting multilevel circulant matvec on a zero-padded vector recovers
`(multiToeplitz n c *ᵥ v) i`. -/
theorem multiCirculant_toeplitzEmbedKernel_mulVec {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [NonUnitalNonAssocSemiring R] {n M : ι → ℕ} [∀ k, NeZero (M k)]
    (hM : ∀ k, 2 * n k - 1 ≤ M k) (c : (ι → ℤ) → R)
    (v : ((k : ι) → Fin (n k)) → R) (i : (k : ι) → Fin (n k)) :
    (multiCirculant M (ZMod.toeplitzEmbedKernel n M c) *ᵥ ZMod.zeroPad n M v)
        (fun k ↦ ((i k).val : ZMod (M k))) =
      (multiToeplitz n c *ᵥ v) i := by
  classical
  have hnM : ∀ k, n k ≤ M k := fun k ↦ by have := (i k).isLt; have := hM k; omega
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun q : (k : ι) → ZMod (M k) ↦ ∀ k, (q k).val < n k)]
  have hzero :
      ∑ q ∈ Finset.univ.filter (fun q : (k : ι) → ZMod (M k) ↦ ¬ ∀ k, (q k).val < n k),
        multiCirculant M (ZMod.toeplitzEmbedKernel n M c)
          (fun k ↦ ((i k).val : ZMod (M k))) q * ZMod.zeroPad n M v q = 0 :=
    Finset.sum_eq_zero fun q hq ↦ by
      rw [ZMod.zeroPad_of_not_lt _ _ _ (Finset.mem_filter.mp hq).2, mul_zero]
  rw [hzero, add_zero]
  refine (Finset.sum_bij (fun (j : (k : ι) → Fin (n k)) _ k ↦ ((j k).val : ZMod (M k)))
    ?_ ?_ ?_ ?_).symm
  · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k ↦ by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le (j k).isLt (hnM k))]
      exact (j k).isLt⟩
  · intro j₁ _ j₂ _ heq; ext k
    have h1 : (((j₁ k).val : ZMod (M k))).val = (j₁ k).val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le (j₁ k).isLt (hnM k))]
    have h2 : (((j₂ k).val : ZMod (M k))).val = (j₂ k).val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le (j₂ k).isLt (hnM k))]
    rw [← h1, ← h2, congrFun heq k]
  · intro q hq
    refine ⟨fun k ↦ ⟨(q k).val, (Finset.mem_filter.mp hq).2 k⟩, Finset.mem_univ _,
      funext fun k ↦ ZMod.natCast_zmod_val (q k)⟩
  · intro j _
    rw [multiCirculant_toeplitzEmbedKernel_apply hM c i j, ZMod.zeroPad_natCast_fin hnM v j]

/-- Exact multi-axis FFT evaluation of complex multilevel Toeplitz matrix-vector multiplication. -/
theorem multiToeplitz_mulVec_eq_piVarIDFT {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n M : ι → ℕ} [∀ k, NeZero (M k)] (hM : ∀ k, 2 * n k - 1 ≤ M k) (c : (ι → ℤ) → ℂ)
    (v : ((k : ι) → Fin (n k)) → ℂ) (i : (k : ι) → Fin (n k)) :
    (multiToeplitz n c *ᵥ v) i =
      ZMod.piVarIDFT M
        (fun m ↦ ZMod.piVarDFT M (ZMod.toeplitzEmbedKernel n M c) m *
          ZMod.piVarDFT M (ZMod.zeroPad n M v) m)
        (fun k ↦ ((i k).val : ZMod (M k))) := by
  rw [← multiCirculant_toeplitzEmbedKernel_mulVec hM c v i, multiCirculant_mulVec_eq_piVarIDFT]

/-- Exact multi-axis FFT evaluation of real multilevel Toeplitz matrix-vector multiplication. -/
theorem multiToeplitz_mulVec_ofReal_eq_piVarIDFT {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n M : ι → ℕ} [∀ k, NeZero (M k)] (hM : ∀ k, 2 * n k - 1 ≤ M k) (c : (ι → ℤ) → ℝ)
    (v : ((k : ι) → Fin (n k)) → ℝ) (i : (k : ι) → Fin (n k)) :
    ((multiToeplitz n c *ᵥ v) i : ℂ) =
      ZMod.piVarIDFT M
        (fun m ↦ ZMod.piVarDFT M (fun s ↦ (ZMod.toeplitzEmbedKernel (R := ℝ) n M c s : ℂ)) m *
          ZMod.piVarDFT M (fun s ↦ (ZMod.zeroPad (R := ℝ) n M v s : ℂ)) m)
        (fun k ↦ ((i k).val : ZMod (M k))) := by
  have hcast : ((multiToeplitz n c *ᵥ v) i : ℂ) =
      (multiToeplitz n (fun z ↦ (c z : ℂ)) *ᵥ fun j ↦ (v j : ℂ)) i := by
    simp [Matrix.mulVec, dotProduct]
  have hk : (fun s ↦ (ZMod.toeplitzEmbedKernel (R := ℝ) n M c s : ℂ)) =
      ZMod.toeplitzEmbedKernel n M (fun z ↦ (c z : ℂ)) :=
    funext fun s ↦ (ZMod.toeplitzEmbedKernel_comp Complex.ofReal_zero n M c s).symm
  have hv : (fun s ↦ (ZMod.zeroPad (R := ℝ) n M v s : ℂ)) =
      ZMod.zeroPad n M (fun j ↦ (v j : ℂ)) :=
    funext fun s ↦ (ZMod.zeroPad_comp Complex.ofReal_zero n M v s).symm
  rw [hcast, multiToeplitz_mulVec_eq_piVarIDFT hM, hk, hv]

/-- Exact multi-axis FFT evaluation of real even-kernel multilevel Toeplitz matvec using the
purely real kernel spectrum. -/
theorem multiToeplitz_mulVec_ofReal_eq_piVarIDFT_of_even {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n M : ι → ℕ} [∀ k, NeZero (M k)] (hM : ∀ k, 2 * n k - 1 ≤ M k) {c : (ι → ℤ) → ℝ}
    (hc : Function.Even c) (v : ((k : ι) → Fin (n k)) → ℝ) (i : (k : ι) → Fin (n k)) :
    ((multiToeplitz n c *ᵥ v) i : ℂ) =
      ZMod.piVarIDFT M
        (fun m ↦
          ((ZMod.piVarDFT M (fun s ↦ (ZMod.toeplitzEmbedKernel (R := ℝ) n M c s : ℂ)) m).re : ℂ) *
            ZMod.piVarDFT M (fun s ↦ (ZMod.zeroPad (R := ℝ) n M v s : ℂ)) m)
        (fun k ↦ ((i k).val : ZMod (M k))) := by
  rw [multiToeplitz_mulVec_ofReal_eq_piVarIDFT hM c v i]
  refine congrArg (fun f ↦ ZMod.piVarIDFT M f (fun k ↦ ((i k).val : ZMod (M k)))) ?_
  ext m; rw [← ZMod.piVarDFT_toeplitzEmbedKernel_eq_ofReal_re_of_even hM hc m]

/-- Restricting 1D circulant matvec on a zero-padded vector recovers
`(TauCeti.toeplitzMatrix n φ *ᵥ v) i`. -/
theorem circulant_toeplitzEmbedKernel1D_mulVec {n M : ℕ} [NeZero M] (hM : 2 * n - 1 ≤ M)
    {R : Type*} [NonUnitalNonAssocSemiring R] (φ : ℤ → R) (v : Fin n → R) (i : Fin n) :
    (Matrix.circulant (ZMod.toeplitzEmbedKernel1D n M φ) *ᵥ ZMod.zeroPad1D n M v)
        (i.val : ZMod M) =
      (TauCeti.toeplitzMatrix n φ *ᵥ v) i := by
  have hnM : n ≤ M := by have := i.isLt; omega
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : ZMod M ↦ q.val < n)]
  have hzero : ∑ q ∈ Finset.univ.filter (fun q : ZMod M ↦ ¬ q.val < n),
      Matrix.circulant (ZMod.toeplitzEmbedKernel1D n M φ) (i.val : ZMod M) q *
        ZMod.zeroPad1D n M v q = 0 :=
    Finset.sum_eq_zero fun q hq ↦ by
      rw [ZMod.zeroPad1D_of_not_lt _ _ _ (Finset.mem_filter.mp hq).2, mul_zero]
  rw [hzero, add_zero]
  refine (Finset.sum_bij (fun (j : Fin n) _ ↦ (j.val : ZMod M)) ?_ ?_ ?_ ?_).symm
  · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le j.isLt hnM)]; exact j.isLt⟩
  · intro j₁ _ j₂ _ heq
    have h1 : (j₁.val : ZMod M).val = j₁.val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le j₁.isLt hnM)]
    have h2 : (j₂.val : ZMod M).val = j₂.val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le j₂.isLt hnM)]
    exact Fin.ext (by rw [← h1, ← h2, heq])
  · intro q hq
    exact ⟨⟨q.val, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, ZMod.natCast_zmod_val q⟩
  · intro j _
    rw [Matrix.circulant_apply, ZMod.toeplitzEmbedKernel1D_sub_fin hM φ i j,
      ZMod.zeroPad1D_natCast_fin hnM v j, TauCeti.toeplitzMatrix_apply]

/-- Exact 1D FFT evaluation of complex `TauCeti.toeplitzMatrix n φ *ᵥ v`. -/
theorem toeplitzMatrix_mulVec_eq_invDFT {n M : ℕ} [NeZero M] (hM : 2 * n - 1 ≤ M)
    (φ : ℤ → ℂ) (v : Fin n → ℂ) (i : Fin n) :
    (TauCeti.toeplitzMatrix n φ *ᵥ v) i =
      (𝓕⁻ (fun m ↦ 𝓕 (ZMod.toeplitzEmbedKernel1D n M φ) m *
        𝓕 (ZMod.zeroPad1D n M v) m)) (i.val : ZMod M) := by
  rw [← circulant_toeplitzEmbedKernel1D_mulVec hM φ v i]
  have hconv : Matrix.circulant (ZMod.toeplitzEmbedKernel1D n M φ) *ᵥ ZMod.zeroPad1D n M v =
      ZMod.cyclicConv (ZMod.toeplitzEmbedKernel1D n M φ) (ZMod.zeroPad1D n M v) := by
    rw [ZMod.cyclicConv_comm]; ext p
    simp [Matrix.mulVec, dotProduct, ZMod.cyclicConv_apply, mul_comm]
  rw [hconv]
  have hinv := congrArg (ZMod.dft.symm)
    (ZMod.dft_cyclicConv (ZMod.toeplitzEmbedKernel1D n M φ) (ZMod.zeroPad1D n M v))
  rw [ZMod.dft.symm_apply_apply] at hinv; exact congrFun hinv (i.val : ZMod M)

/-- Exact 1D FFT evaluation of real `TauCeti.toeplitzMatrix n φ *ᵥ v`. -/
theorem toeplitzMatrix_mulVec_ofReal_eq_invDFT {n M : ℕ} [NeZero M] (hM : 2 * n - 1 ≤ M)
    (φ : ℤ → ℝ) (v : Fin n → ℝ) (i : Fin n) :
    ((TauCeti.toeplitzMatrix n φ *ᵥ v) i : ℂ) =
      (𝓕⁻ (fun m ↦ 𝓕 (fun s ↦ (ZMod.toeplitzEmbedKernel1D (R := ℝ) n M φ s : ℂ)) m *
        𝓕 (fun s ↦ (ZMod.zeroPad1D (R := ℝ) n M v s : ℂ)) m)) (i.val : ZMod M) := by
  have hcast : ((TauCeti.toeplitzMatrix n φ *ᵥ v) i : ℂ) =
      (TauCeti.toeplitzMatrix n (fun k ↦ (φ k : ℂ)) *ᵥ fun j ↦ (v j : ℂ)) i := by
    simp [Matrix.mulVec, dotProduct]
  have hφ : (fun s ↦ (ZMod.toeplitzEmbedKernel1D (R := ℝ) n M φ s : ℂ)) =
      ZMod.toeplitzEmbedKernel1D n M (fun k ↦ (φ k : ℂ)) :=
    funext fun s ↦ (ZMod.toeplitzEmbedKernel1D_comp Complex.ofReal_zero n M φ s).symm
  have hv : (fun s ↦ (ZMod.zeroPad1D (R := ℝ) n M v s : ℂ)) =
      ZMod.zeroPad1D n M (fun j ↦ (v j : ℂ)) :=
    funext fun s ↦ (ZMod.zeroPad1D_comp Complex.ofReal_zero n M v s).symm
  rw [hcast, toeplitzMatrix_mulVec_eq_invDFT hM, hφ, hv]

/-- Exact 1D FFT evaluation of real even-kernel `TauCeti.toeplitzMatrix n φ *ᵥ v` using the
purely real kernel spectrum. -/
theorem toeplitzMatrix_mulVec_ofReal_eq_invDFT_of_even {n M : ℕ} [NeZero M] (hM : 2 * n - 1 ≤ M)
    {φ : ℤ → ℝ} (hφ : Function.Even φ) (v : Fin n → ℝ) (i : Fin n) :
    ((TauCeti.toeplitzMatrix n φ *ᵥ v) i : ℂ) =
      (𝓕⁻ (fun m ↦
        ((𝓕 (fun s ↦ (ZMod.toeplitzEmbedKernel1D (R := ℝ) n M φ s : ℂ)) m).re : ℂ) *
          𝓕 (fun s ↦ (ZMod.zeroPad1D (R := ℝ) n M v s : ℂ)) m)) (i.val : ZMod M) := by
  rw [toeplitzMatrix_mulVec_ofReal_eq_invDFT hM φ v i]
  refine congrFun (congrArg ZMod.dft.symm ?_) (i.val : ZMod M)
  ext m; rw [← ZMod.dft_toeplitzEmbedKernel1D_eq_ofReal_re_of_even hM hφ m]

end CirculantEmbedding

end Matrix

/-! ### Concrete Positive and Negative Nontrivial Witnesses -/

namespace ZMod

section Witnesses

/-- Symmetric real Toeplitz kernel (`0 ↦ 1`, `±1 ↦ 3 / 4`, `±2 ↦ 1 / 5`, else `0`) whose
`3 × 3` Toeplitz matrix is positive definite while its `M = 6` circulant embedding has a
strictly negative Nyquist eigenvalue `-1 / 10`. -/
@[expose] noncomputable def negSpecToeplitzKernel (k : ℤ) : ℝ :=
  if k = 0 then 1 else if k = 1 ∨ k = -1 then 3 / 4
  else if k = 2 ∨ k = -2 then 1 / 5 else 0

theorem negSpecToeplitzKernel_def : negSpecToeplitzKernel = fun k : ℤ ↦
    if k = 0 then (1 : ℝ) else if k = 1 ∨ k = -1 then 3 / 4
    else if k = 2 ∨ k = -2 then 1 / 5 else 0 := by rfl

@[simp, grind =] theorem negSpecToeplitzKernel_apply (k : ℤ) : negSpecToeplitzKernel k =
    if k = 0 then 1 else if k = 1 ∨ k = -1 then 3 / 4
    else if k = 2 ∨ k = -2 then 1 / 5 else 0 := by rfl

/-- `ZMod.negSpecToeplitzKernel` is even on `ℤ`. -/
theorem negSpecToeplitzKernel_even : Function.Even negSpecToeplitzKernel := by
  intro k; simp only [negSpecToeplitzKernel_apply]
  have h0 : (-k = 0) ↔ (k = 0) := neg_eq_zero
  have h1 : (-k = 1 ∨ -k = -1) ↔ (k = 1 ∨ k = -1) := by omega
  have h2 : (-k = 2 ∨ -k = -2) ↔ (k = 2 ∨ k = -2) := by omega
  simp only [h0, h1, h2]

/-- At the Nyquist mode `(3 : ZMod 6)`, the 1D DFT of the `M = 6 ≥ 2 * 3 - 1` circulant embedding
of `ZMod.negSpecToeplitzKernel` is purely real (`im = 0`) and equals `-1 / 10 < 0`. -/
theorem dft_toeplitzEmbedKernel1D_negSpec_three :
    (𝓕 (fun j ↦ (toeplitzEmbedKernel1D (R := ℝ) 3 6 negSpecToeplitzKernel j : ℂ)) (3 : ZMod 6)).im =
        0 ∧
      (𝓕 (fun j ↦ (toeplitzEmbedKernel1D (R := ℝ) 3 6 negSpecToeplitzKernel j : ℂ))
        (3 : ZMod 6)).re = -1 / 10 ∧
      (𝓕 (fun j ↦ (toeplitzEmbedKernel1D (R := ℝ) 3 6 negSpecToeplitzKernel j : ℂ))
        (3 : ZMod 6)).re < 0 := by
  have him := dft_toeplitzEmbedKernel1D_im_eq_zero_of_even (n := 3) (M := 6) (by decide)
    negSpecToeplitzKernel_even 3
  have hhalf : stdAddChar (3 : ZMod 6) = -1 := stdAddChar_half_period (h := 3) rfl
  have huniv : (Finset.univ : Finset (ZMod 6)) = {0, 1, 2, 3, 4, 5} := by decide
  have hval : 𝓕 (fun j ↦ (toeplitzEmbedKernel1D (R := ℝ) 3 6 negSpecToeplitzKernel j : ℂ))
      (3 : ZMod 6) = (-1 / 10 : ℂ) := by
    rw [dft_apply, huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have hs0 : signedDisp? 3 6 0 = some 0 := by decide
    have hs1 : signedDisp? 3 6 1 = some 1 := by decide
    have hs2 : signedDisp? 3 6 2 = some 2 := by decide
    have hs3 : signedDisp? 3 6 3 = none := by decide
    have hs4 : signedDisp? 3 6 4 = some (-2) := by decide
    have hs5 : signedDisp? 3 6 5 = some (-1) := by decide
    have h0 : -(0 * (3 : ZMod 6)) = 0 := by decide
    have h1 : -(1 * (3 : ZMod 6)) = 3 := by decide
    have h2 : -(2 * (3 : ZMod 6)) = 0 := by decide
    have h3 : -(3 * (3 : ZMod 6)) = 3 := by decide
    have h4 : -(4 * (3 : ZMod 6)) = 0 := by decide
    have h5 : -(5 * (3 : ZMod 6)) = 3 := by decide
    simp only [smul_eq_mul, h0, h1, h2, h3, h4, h5, AddChar.map_zero_eq_one, hhalf,
      toeplitzEmbedKernel1D_apply, hs0, hs1, hs2, hs3, hs4, hs5, Option.elim_some, Option.elim_none]
    norm_num [negSpecToeplitzKernel_apply]
  have hre : (𝓕 (fun j ↦ (toeplitzEmbedKernel1D (R := ℝ) 3 6 negSpecToeplitzKernel j : ℂ))
      (3 : ZMod 6)).re = -1 / 10 := by rw [hval]; norm_num
  exact ⟨him, hre, by linarith⟩

/-- Anisotropic embedding moduli `![3, 4]` for the $2 \times 2$ BTTB witness. -/
@[expose] def bttbTwoByTwoMod : Fin 2 → ℕ := ![3, 4]

theorem bttbTwoByTwoMod_def : bttbTwoByTwoMod = ![3, 4] := by rfl

@[simp, grind =] theorem bttbTwoByTwoMod_apply (k : Fin 2) : bttbTwoByTwoMod k = ![3, 4] k := by
  rfl

/-- `NeZero` instance for every coordinate of `ZMod.bttbTwoByTwoMod`. -/
instance instNeZeroBttbTwoByTwoMod (k : Fin 2) : NeZero (bttbTwoByTwoMod k) := by
  fin_cases k <;> exact ⟨by decide⟩

/-- Anisotropic even real 2D Toeplitz kernel (`4` at `(0, 0)`, `-1` at `(±1, 0)`, `2` at
`(0, ±1)`, `1 / 2` at `(±1, ±1)`, else `0`). -/
@[expose] noncomputable def bttbTwoByTwoKernel (z : Fin 2 → ℤ) : ℝ :=
  if z 0 = 0 ∧ z 1 = 0 then 4 else if (z 0 = 1 ∨ z 0 = -1) ∧ z 1 = 0 then -1
  else if z 0 = 0 ∧ (z 1 = 1 ∨ z 1 = -1) then 2
  else if (z 0 = 1 ∨ z 0 = -1) ∧ (z 1 = 1 ∨ z 1 = -1) then 1 / 2 else 0

theorem bttbTwoByTwoKernel_def : bttbTwoByTwoKernel = fun z : Fin 2 → ℤ ↦
    if z 0 = 0 ∧ z 1 = 0 then (4 : ℝ) else if (z 0 = 1 ∨ z 0 = -1) ∧ z 1 = 0 then -1
    else if z 0 = 0 ∧ (z 1 = 1 ∨ z 1 = -1) then 2
    else if (z 0 = 1 ∨ z 0 = -1) ∧ (z 1 = 1 ∨ z 1 = -1) then 1 / 2 else 0 := by rfl

@[simp, grind =] theorem bttbTwoByTwoKernel_apply (z : Fin 2 → ℤ) : bttbTwoByTwoKernel z =
    if z 0 = 0 ∧ z 1 = 0 then 4 else if (z 0 = 1 ∨ z 0 = -1) ∧ z 1 = 0 then -1
    else if z 0 = 0 ∧ (z 1 = 1 ∨ z 1 = -1) then 2
    else if (z 0 = 1 ∨ z 0 = -1) ∧ (z 1 = 1 ∨ z 1 = -1) then 1 / 2 else 0 := by rfl

/-- `ZMod.bttbTwoByTwoKernel` is even on `Fin 2 → ℤ`. -/
theorem bttbTwoByTwoKernel_even : Function.Even bttbTwoByTwoKernel := by
  intro z; simp only [bttbTwoByTwoKernel_apply, Pi.neg_apply]
  have h00 : (-z 0 = 0) ↔ (z 0 = 0) := neg_eq_zero
  have h10 : (-z 1 = 0) ↔ (z 1 = 0) := neg_eq_zero
  have h01 : (-z 0 = 1 ∨ -z 0 = -1) ↔ (z 0 = 1 ∨ z 0 = -1) := by omega
  have h11 : (-z 1 = 1 ∨ -z 1 = -1) ↔ (z 1 = 1 ∨ z 1 = -1) := by omega
  simp only [h00, h10, h01, h11]

/-- Every Fourier mode of the $3 \times 4$ circulant embedding of `ZMod.bttbTwoByTwoKernel` has
zero imaginary part. -/
theorem piVarDFT_toeplitzEmbedKernel_bttbTwoByTwo_im_eq_zero
    (m : (k : Fin 2) → ZMod (bttbTwoByTwoMod k)) :
    (piVarDFT bttbTwoByTwoMod
      (fun s ↦ (toeplitzEmbedKernel (R := ℝ) ![2, 2] bttbTwoByTwoMod bttbTwoByTwoKernel s : ℂ))
      m).im = 0 :=
  piVarDFT_toeplitzEmbedKernel_im_eq_zero_of_even
    (fun k ↦ by fin_cases k <;> decide) bttbTwoByTwoKernel_even m

/-- Concrete $2 \times 2$ input vector `2 * i 0 - i 1 + 1` on `![2, 2]`. -/
@[expose] noncomputable def bttbTwoByTwoInput (i : (k : Fin 2) → Fin (![2, 2] k)) : ℝ :=
  2 * (i 0 : ℝ) - (i 1 : ℝ) + 1

theorem bttbTwoByTwoInput_def : bttbTwoByTwoInput = fun i : (k : Fin 2) → Fin (![2, 2] k) ↦
    2 * (i 0 : ℝ) - (i 1 : ℝ) + 1 := by rfl

@[simp, grind =] theorem bttbTwoByTwoInput_apply (i : (k : Fin 2) → Fin (![2, 2] k)) :
    bttbTwoByTwoInput i = 2 * (i 0 : ℝ) - (i 1 : ℝ) + 1 := by rfl

end Witnesses

end ZMod

namespace Matrix

section Witnesses

/-- The `3 × 3` Toeplitz matrix `TauCeti.toeplitzMatrix 3 ZMod.negSpecToeplitzKernel` is
strictly positive definite via an exact sum-of-squares Cholesky factorization. -/
theorem posDef_toeplitzMatrix_negSpecToeplitzKernel :
    (TauCeti.toeplitzMatrix 3 ZMod.negSpecToeplitzKernel).PosDef := by
  have hsymm : (TauCeti.toeplitzMatrix 3 ZMod.negSpecToeplitzKernel).IsHermitian := by
    rw [Matrix.IsHermitian, TauCeti.conjTranspose_toeplitzMatrix]
    congr 1; ext k; simpa using ZMod.negSpecToeplitzKernel_even k
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
  have hquad : star x ⬝ᵥ (TauCeti.toeplitzMatrix 3 ZMod.negSpecToeplitzKernel *ᵥ x) =
      (x 0 + 3 / 4 * x 1 + 1 / 5 * x 2) ^ 2 +
        7 / 16 * (x 1 + 48 / 35 * x 2) ^ 2 + 24 / 175 * (x 2) ^ 2 := by
    simp only [Fin.sum_univ_three, dotProduct, Matrix.mulVec, TauCeti.toeplitzMatrix_apply,
      star_trivial, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat]
    norm_num [ZMod.negSpecToeplitzKernel_apply]; ring
  rw [hquad]
  have ht1 : 0 ≤ (x 0 + 3 / 4 * x 1 + 1 / 5 * x 2) ^ 2 := sq_nonneg _
  have ht2 : 0 ≤ 7 / 16 * (x 1 + 48 / 35 * x 2) ^ 2 := by positivity
  have ht3 : 0 ≤ 24 / 175 * (x 2) ^ 2 := by positivity
  refine lt_of_le_of_ne (by linarith) (Ne.symm fun heq ↦ hx ?_)
  have hx2 : x 2 = 0 := sq_eq_zero_iff.mp (by linarith)
  have hx1 : x 1 = 0 := by
    have hsum1 := sq_eq_zero_iff.mp (show (x 1 + 48 / 35 * x 2) ^ 2 = 0 by linarith); linarith
  have hx0 : x 0 = 0 := by
    have hsum0 := sq_eq_zero_iff.mp (show (x 0 + 3 / 4 * x 1 + 1 / 5 * x 2) ^ 2 = 0 by linarith)
    linarith
  ext i; fin_cases i <;> [exact hx0; exact hx1; exact hx2]

/-- Exact 1D FFT matvec agreement and evaluation for `TauCeti.toeplitzMatrix 3
ZMod.negSpecToeplitzKernel *ᵥ ![1, 2, -1]` despite the negative Nyquist mode at `M = 6`. -/
theorem toeplitzMatrix_negSpecToeplitzKernel_mulVec_fft (i : Fin 3) :
    ((TauCeti.toeplitzMatrix 3 ZMod.negSpecToeplitzKernel *ᵥ ![1, 2, -1]) i : ℂ) =
      (𝓕⁻ (fun m ↦
        ((𝓕 (fun s ↦
          (ZMod.toeplitzEmbedKernel1D (R := ℝ) 3 6 ZMod.negSpecToeplitzKernel s : ℂ)) m).re : ℂ) *
          𝓕 (fun s ↦ (ZMod.zeroPad1D (R := ℝ) 3 6 (![1, 2, -1] : Fin 3 → ℝ) s : ℂ)) m))
        (i.val : ZMod 6) ∧
      (TauCeti.toeplitzMatrix 3 ZMod.negSpecToeplitzKernel *ᵥ ![1, 2, -1]) i =
        (![23 / 10, 2, 7 / 10] : Fin 3 → ℝ) i := by
  refine ⟨toeplitzMatrix_mulVec_ofReal_eq_invDFT_of_even (n := 3) (M := 6) (by decide)
    ZMod.negSpecToeplitzKernel_even ![1, 2, -1] i, ?_⟩
  fin_cases i <;>
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, TauCeti.toeplitzMatrix_apply,
        Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
        Nat.cast_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      norm_num [ZMod.negSpecToeplitzKernel_apply]

/-- The anisotropic $2 \times 2$ BTTB matrix `multiToeplitz ![2, 2] ZMod.bttbTwoByTwoKernel` is
symmetric. -/
theorem isSymm_multiToeplitz_bttbTwoByTwo :
    (multiToeplitz ![2, 2] ZMod.bttbTwoByTwoKernel).IsSymm :=
  isSymm_multiToeplitz_of_even ZMod.bttbTwoByTwoKernel_even

private def bttbPt (a b : Fin 2) : (k : Fin 2) → Fin (![2, 2] k)
  | 0 => a
  | 1 => b

private lemma sum_bttb_grid (f : ((k : Fin 2) → Fin (![2, 2] k)) → ℝ) :
    ∑ j : (k : Fin 2) → Fin (![2, 2] k), f j =
      f (bttbPt 0 0) + f (bttbPt 0 1) + f (bttbPt 1 0) + f (bttbPt 1 1) := by
  have hbij : Function.Bijective (fun p : Fin 2 × Fin 2 ↦ bttbPt p.1 p.2) := by
    refine ⟨fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ Prod.ext (congrFun h 0) (congrFun h 1), ?_⟩
    intro j; exact ⟨⟨j 0, j 1⟩, funext fun k ↦ by fin_cases k <;> rfl⟩
  rw [← Fintype.sum_bijective _ hbij _ _ (fun _ ↦ rfl), Fintype.sum_prod_type,
    Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; ring

/-- Exact $3 \times 4$ FFT matvec identity and explicit corner evaluations `(0, 0) ↦ 2` and
`(1, 1) ↦ 29 / 2` for the anisotropic $2 \times 2$ BTTB matrix. -/
theorem multiToeplitz_bttbTwoByTwo_mulVec_fft (i : (k : Fin 2) → Fin (![2, 2] k)) :
    ((multiToeplitz ![2, 2] ZMod.bttbTwoByTwoKernel *ᵥ ZMod.bttbTwoByTwoInput) i : ℂ) =
      ZMod.piVarIDFT ZMod.bttbTwoByTwoMod
        (fun m ↦
          ((ZMod.piVarDFT ZMod.bttbTwoByTwoMod
            (fun s ↦ (ZMod.toeplitzEmbedKernel (R := ℝ) ![2, 2] ZMod.bttbTwoByTwoMod
              ZMod.bttbTwoByTwoKernel s : ℂ)) m).re : ℂ) *
            ZMod.piVarDFT ZMod.bttbTwoByTwoMod
              (fun s ↦ (ZMod.zeroPad (R := ℝ) ![2, 2] ZMod.bttbTwoByTwoMod
                ZMod.bttbTwoByTwoInput s : ℂ)) m)
        (fun k ↦ ((i k).val : ZMod (ZMod.bttbTwoByTwoMod k))) ∧
      (multiToeplitz ![2, 2] ZMod.bttbTwoByTwoKernel *ᵥ ZMod.bttbTwoByTwoInput)
        (fun k ↦ ⟨0, by fin_cases k <;> decide⟩) = 2 ∧
      (multiToeplitz ![2, 2] ZMod.bttbTwoByTwoKernel *ᵥ ZMod.bttbTwoByTwoInput)
        (fun k ↦ ⟨1, by fin_cases k <;> decide⟩) = 29 / 2 := by
  refine ⟨multiToeplitz_mulVec_ofReal_eq_piVarIDFT_of_even
    (fun k ↦ by fin_cases k <;> decide) ZMod.bttbTwoByTwoKernel_even
    ZMod.bttbTwoByTwoInput i, ?_, ?_⟩
  all_goals
    rw [Matrix.mulVec, dotProduct, sum_bttb_grid]
    simp only [multiToeplitz_apply, ZMod.bttbTwoByTwoInput_apply, ZMod.bttbTwoByTwoKernel_apply,
      bttbPt]
    norm_num

end Witnesses

end Matrix
