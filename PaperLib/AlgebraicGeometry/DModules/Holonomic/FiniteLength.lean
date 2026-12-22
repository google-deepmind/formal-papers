module

public import PaperLib.AlgebraicGeometry.DModules.Holonomic.Basic

/-!
# Finite Length and Abelian Closure of Holonomic Modules over the Weyl Algebra

This module establishes the quantitative submodule chain-length bound
`r ^ 2 ≤ 9 ^ card σ * (2 * card σ).factorial * C ^ 2` for holonomic filtrations over
`WeylAlgebra K σ` in characteristic zero, deduces simultaneous Noetherianity, Artinianity (finite
length), and finite generation (`IsHolonomic.isNoetherian`, `IsHolonomic.isArtinian`,
`IsHolonomic.moduleFinite`), and proves full abelian two-out-of-three closure under submodules,
quotients, and extensions (`IsHolonomic.of_injective`, `IsHolonomic.of_surjective`,
`isHolonomic_iff_of_shortExact`).

## Main declarations

- `WeylAlgebra.strictMono_chain_bound_of_isHolonomicFiltration`: quantitative bound on the length
  of any strictly ascending chain of `WeylAlgebra K σ`-submodules in a module with a holonomic
  filtration.
- `WeylAlgebra.IsHolonomic.isNoetherian`, `WeylAlgebra.IsHolonomic.isArtinian`,
  `WeylAlgebra.IsHolonomic.moduleFinite`: Noetherian, Artinian (finite length), and finitely
  generated properties of holonomic modules.
- `WeylAlgebra.IsHolonomic.of_injective`, `WeylAlgebra.IsHolonomic.of_surjective`,
  `WeylAlgebra.isHolonomic_iff_of_shortExact`: closure of holonomic modules under submodules,
  quotients, and extensions in short exact sequences.
-/

public section

namespace WeylAlgebra

/-! ### Quantitative chain-length bound, finite length, and abelian closure -/

section ChainBoundAndAbelianClosure

variable {K σ M : Type*} [Field K] [CharZero K] [Fintype σ]
  [AddCommGroup M] [Module K M] [Module (WeylAlgebra K σ) M]
  [IsScalarTower K (WeylAlgebra K σ) M]

omit [CharZero K] [Fintype σ] in
private lemma mem_iSup_monotone_nat {N : Type*} [AddCommGroup N] [Module K N]
    {Γ : ℕ → Submodule K N} (hmono : Monotone Γ) (htop : (⨆ k : ℕ, Γ k) = ⊤) (x : N) :
    ∃ k : ℕ, x ∈ Γ k :=
  (Submodule.mem_iSup_of_directed Γ hmono.directed_le).mp (htop ▸ Submodule.mem_top)

omit [CharZero K] [Fintype σ] in
private lemma isBernsteinFiltration_comap {N : Type*} [AddCommGroup N] [Module K N]
    [Module (WeylAlgebra K σ) N] [IsScalarTower K (WeylAlgebra K σ) N]
    (f : N →ₗ[WeylAlgebra K σ] M) {Γ : ℕ → Submodule K M} (hΓ : IsBernsteinFiltration K σ Γ) :
    IsBernsteinFiltration K σ fun k ↦ (Γ k).comap (f.restrictScalars K) :=
  (isBernsteinFiltration_iff K σ _).mpr ⟨fun _ _ hkl ↦ Submodule.comap_mono (hΓ.mono hkl),
    fun _ _ a ha x hx ↦ by
      change f (a • x) ∈ Γ _; rw [f.map_smul]; exact hΓ.smul_mem ha hx⟩

omit [CharZero K] [Fintype σ] in
private lemma isBernsteinFiltration_map {Q : Type*} [AddCommGroup Q] [Module K Q]
    [Module (WeylAlgebra K σ) Q] [IsScalarTower K (WeylAlgebra K σ) Q]
    (f : M →ₗ[WeylAlgebra K σ] Q) {Γ : ℕ → Submodule K M} (hΓ : IsBernsteinFiltration K σ Γ) :
    IsBernsteinFiltration K σ fun k ↦ (Γ k).map (f.restrictScalars K) :=
  (isBernsteinFiltration_iff K σ _).mpr ⟨fun _ _ hkl ↦ Submodule.map_mono (hΓ.mono hkl),
    fun _ _ a ha _ ⟨m, hm, hm_eq⟩ ↦
      ⟨a • m, hΓ.smul_mem ha hm, (f.map_smul a m).trans (congrArg (a • ·) hm_eq)⟩⟩

/-- **Quantitative submodule chain-length bound for holonomic filtrations**: if `Γ` is an
exhaustive `bernsteinFiltration K σ`-module filtration on `M` satisfying
`finrank K (Γ k) ≤ C * (k + 1) ^ card σ` for `k ≥ k₀`, then every strict chain
`N : Fin (r + 1) → Submodule (WeylAlgebra K σ) M` (`StrictMono N`) satisfies
`r ^ 2 ≤ 9 ^ card σ * (2 * card σ).factorial * C ^ 2`. -/
theorem strictMono_chain_bound_of_isHolonomicFiltration {Γ : ℕ → Submodule K M}
    (hΓ : IsBernsteinFiltration K σ Γ) (htop : (⨆ k : ℕ, Γ k) = ⊤)
    [∀ k, Module.Finite K (Γ k)] {C k₀ : ℕ}
    (hbound : ∀ k ≥ k₀, Module.finrank K (Γ k) ≤ C * (k + 1) ^ Fintype.card σ)
    {r : ℕ} (N : Fin (r + 1) → Submodule (WeylAlgebra K σ) M) (hN : StrictMono N) :
    r ^ 2 ≤ 9 ^ Fintype.card σ * (2 * Fintype.card σ).factorial * C ^ 2 := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  choose x hx_mem hx_not using fun i : Fin r ↦
    exists_mem_notMem_of_lt (hN i.castSucc_lt_succ)
  choose dx hdx using fun i : Fin r ↦ mem_iSup_monotone_nat hΓ.mono htop (x i)
  let d : ℕ := Finset.univ.sup dx
  have hx_d : ∀ i : Fin r, x i ∈ Γ d := fun i ↦
    hΓ.mono (Finset.le_sup (f := dx) (Finset.mem_univ i)) (hdx i)
  let k : ℕ := max (max k₀ (d + 1)) 1
  have hk_pos : 1 ≤ k := le_max_right _ _
  have hd_le : d + 1 ≤ k := (le_max_right _ _).trans (le_max_left _ _)
  have hk0_le : k₀ ≤ 2 * k + d := by
    have : k₀ ≤ k := (le_max_left _ _).trans (le_max_left _ _); omega
  set n := Fintype.card σ
  let V : Fin (r + 1) → Submodule K M := fun j ↦ Γ (2 * k + d) ⊓ (N j).restrictScalars K
  have hV_fin : ∀ j, Module.Finite K (V j) := fun j ↦
    Module.Finite.of_injective (Submodule.inclusion (inf_le_left : V j ≤ Γ (2 * k + d)))
      (Submodule.inclusion_injective _)
  have hjoseph_step : ∀ i : Fin r,
      (k + 2 * n).choose (2 * n) ≤
        (Module.finrank K (V i.succ) - Module.finrank K (V i.castSucc)) ^ 2 := fun i ↦ by
    let π : M →ₗ[WeylAlgebra K σ] M ⧸ N i.castSucc := (N i.castSucc).mkQ
    let ΓQ : ℕ → Submodule K (M ⧸ N i.castSucc) := fun m ↦
      (Γ (m + d) ⊓ (N i.succ).restrictScalars K).map (π.restrictScalars K)
    have hΓQ : IsBernsteinFiltration K σ ΓQ :=
      isBernsteinFiltration_map π <| (isBernsteinFiltration_iff K σ _).mpr ⟨fun _ _ hkl ↦
        inf_le_inf_right _ (hΓ.mono (Nat.add_le_add_right hkl d)),
        fun p q a ha y hy ↦ ⟨by
          change a • y ∈ Γ ((p + q) + d)
          rw [show (p + q) + d = p + (q + d) by omega]; exact hΓ.smul_mem ha hy.1,
          (N i.succ).smul_mem a hy.2⟩⟩
    have hΓQ0 : ΓQ 0 ≠ ⊥ := fun hbot ↦ by
      have hπx : π (x i) ∈ ΓQ 0 := ⟨x i, ⟨by simpa using hx_d i, hx_mem i⟩, rfl⟩
      rw [hbot, Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hπx
      exact hx_not i hπx
    have : Module.Finite K (ΓQ (2 * k)) := Module.Finite.map (V i.succ) (π.restrictScalars K)
    have hsq := choose_le_finrank_sq hΓQ hΓQ0 k
    let resπ : V i.succ →ₗ[K] M ⧸ N i.castSucc := (π.restrictScalars K).domRestrict (V i.succ)
    have hrange_eq : LinearMap.range resπ = ΓQ (2 * k) := by
      ext y; exact ⟨fun ⟨z, hz⟩ ↦ ⟨z.val, z.property, hz⟩, fun ⟨z, hz, hy⟩ ↦ ⟨⟨z, hz⟩, hy⟩⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker resπ
    have hle_N : N i.castSucc ≤ N i.succ := (hN i.castSucc_lt_succ).le
    have hker_eq : LinearMap.ker resπ = (V i.castSucc).comap (V i.succ).subtype := by
      ext ⟨z, hz⟩; change Submodule.Quotient.mk z = (0 : M ⧸ N i.castSucc) ↔ z ∈ V i.castSucc
      rw [Submodule.Quotient.mk_eq_zero]; exact ⟨fun h ↦ ⟨hz.1, h⟩, fun h ↦ h.2⟩
    have hker_dim : Module.finrank K (LinearMap.ker resπ) = Module.finrank K (V i.castSucc) := by
      rw [hker_eq]
      exact ({ toFun := fun y ↦ ⟨y.val.val, y.property⟩
               invFun := fun z ↦ ⟨⟨z.val, z.property.1, hle_N z.property.2⟩, z.property⟩
               left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
               map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
        (V i.castSucc).comap (V i.succ).subtype ≃ₗ[K] V i.castSucc).finrank_eq
    rwa [show Module.finrank K (ΓQ (2 * k)) =
      Module.finrank K (V i.succ) - Module.finrank K (V i.castSucc) by
        rw [hrange_eq, hker_dim] at hrn; omega] at hsq
  let mStep : Fin r → ℕ := fun i ↦ Module.finrank K (V i.succ) - Module.finrank K (V i.castSucc)
  have hV_mono : ∀ i : Fin r, Module.finrank K (V i.castSucc) ≤ Module.finrank K (V i.succ) :=
    fun i ↦ Submodule.finrank_mono
      (inf_le_inf_left _ (Submodule.restrictScalars_mono K (hN i.castSucc_lt_succ).le))
  have hsum_le : ∑ i : Fin r, mStep i ≤ Module.finrank K (V (Fin.last r)) := by
    have htele : ∀ s : ℕ, (hs : s ≤ r) →
        ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i.val < s), mStep i + Module.finrank K (V 0) =
          Module.finrank K (V ⟨s, Nat.lt_succ_of_le hs⟩) := by
      intro s; induction s with
      | zero =>
        intro _; rw [show Finset.univ.filter (fun i : Fin r ↦ i.val < 0) = ∅ by ext; simp]
        simp; rfl
      | succ s ih =>
        intro hs; let i₀ : Fin r := ⟨s, hs⟩
        have hfilt : Finset.univ.filter (fun i : Fin r ↦ i.val < s + 1) =
            insert i₀ (Finset.univ.filter (fun i : Fin r ↦ i.val < s)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, i₀]; omega
        rw [hfilt, Finset.sum_insert (by simp [i₀]), add_assoc, ih (Nat.le_of_lt hs),
          add_comm (mStep i₀)]
        have hle0 := hV_mono i₀; dsimp only [mStep]
        rw [show i₀.castSucc = ⟨s, Nat.lt_succ_of_le (Nat.le_of_lt hs)⟩ from rfl,
          show i₀.succ = ⟨s + 1, Nat.lt_succ_of_le hs⟩ from rfl] at hle0 ⊢
        omega
    have hfull := htele r le_rfl
    rw [show Finset.univ.filter (fun i : Fin r ↦ i.val < r) = Finset.univ by ext; simp] at hfull
    change ∑ i : Fin r, mStep i + _ = Module.finrank K (V (Fin.last r)) at hfull; omega
  obtain ⟨i₀, _, hmin⟩ := Finset.exists_min_image Finset.univ mStep
    ⟨⟨0, Nat.pos_of_ne_zero hr0⟩, Finset.mem_univ _⟩
  have hr_mul : r * mStep i₀ ≤ 3 ^ n * C * k ^ n := by
    calc
      r * mStep i₀ = ∑ _i : Fin r, mStep i₀ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ i : Fin r, mStep i := Finset.sum_le_sum fun i hi ↦ hmin i hi
      _ ≤ Module.finrank K (Γ (2 * k + d)) := hsum_le.trans (Submodule.finrank_mono inf_le_left)
      _ ≤ C * (3 * k) ^ n :=
        (hbound (2 * k + d) hk0_le).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) n))
      _ = 3 ^ n * C * k ^ n := by rw [mul_pow]; ring
  have hmain : r ^ 2 * k ^ (2 * n) ≤ (9 ^ n * (2 * n).factorial * C ^ 2) * k ^ (2 * n) := by
    calc
      r ^ 2 * k ^ (2 * n) ≤ r ^ 2 * ((2 * n).factorial * mStep i₀ ^ 2) :=
        Nat.mul_le_mul_left _ ((pow_le_factorial_mul_choose k (2 * n)).trans
          (Nat.mul_le_mul_left _ (hjoseph_step i₀)))
      _ = (2 * n).factorial * (r * mStep i₀) ^ 2 := by ring
      _ ≤ (2 * n).factorial * (3 ^ n * C * k ^ n) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr_mul 2)
      _ = (9 ^ n * (2 * n).factorial * C ^ 2) * k ^ (2 * n) := by
        have h9 : (3 ^ n) ^ 2 = 9 ^ n := by rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
        calc
          (2 * n).factorial * (3 ^ n * C * k ^ n) ^ 2
            = (2 * n).factorial * ((3 ^ n) ^ 2 * C ^ 2 * (k ^ n) ^ 2) := by ring
          _ = (9 ^ n * (2 * n).factorial * C ^ 2) * k ^ (2 * n) := by
            rw [h9, ← pow_mul, mul_comm n 2]; ring
  exact Nat.le_of_mul_le_mul_right hmain (Nat.pow_pos (by omega))

/-- Every holonomic left `WeylAlgebra K σ`-module is Noetherian. -/
theorem IsHolonomic.isNoetherian (hM : IsHolonomic K σ M) :
    IsNoetherian (WeylAlgebra K σ) M := by
  obtain ⟨Γ, hΓ⟩ := (isHolonomic_iff K σ M).mp hM
  obtain ⟨hΓ, htop, hfin, C, k₀, hbound⟩ := (isHolonomicFiltration_iff K σ Γ).mp hΓ
  rw [isNoetherian_iff]
  exact RelEmbedding.wellFounded_iff_isEmpty.mpr ⟨fun f ↦ by
    let B := 9 ^ Fintype.card σ * (2 * Fintype.card σ).factorial * C ^ 2
    let N : Fin ((B + 1) + 1) → Submodule (WeylAlgebra K σ) M := fun i ↦ f i.val
    have hstrict : StrictMono N := fun i j hij ↦ f.map_rel_iff.mpr (show j.val > i.val from hij)
    have hb := strictMono_chain_bound_of_isHolonomicFiltration hΓ htop hbound N hstrict
    have : B < (B + 1) ^ 2 := by nlinarith
    omega⟩

/-- Every holonomic left `WeylAlgebra K σ`-module is Artinian. -/
theorem IsHolonomic.isArtinian (hM : IsHolonomic K σ M) :
    IsArtinian (WeylAlgebra K σ) M := by
  obtain ⟨Γ, hΓ⟩ := (isHolonomic_iff K σ M).mp hM
  obtain ⟨hΓ, htop, hfin, C, k₀, hbound⟩ := (isHolonomicFiltration_iff K σ Γ).mp hΓ
  exact RelEmbedding.wellFounded_iff_isEmpty.mpr ⟨fun f ↦ by
    let B := 9 ^ Fintype.card σ * (2 * Fintype.card σ).factorial * C ^ 2
    let N : Fin ((B + 1) + 1) → Submodule (WeylAlgebra K σ) M := fun i ↦ f (B + 1 - i.val)
    have hstrict : StrictMono N := fun i j hij ↦
      f.map_rel_iff.mpr (show B + 1 - i.val > B + 1 - j.val by omega)
    have hb := strictMono_chain_bound_of_isHolonomicFiltration hΓ htop hbound N hstrict
    have : B < (B + 1) ^ 2 := by nlinarith
    omega⟩

/-- Every holonomic left `WeylAlgebra K σ`-module is finitely generated over `WeylAlgebra K σ`. -/
theorem IsHolonomic.moduleFinite (hM : IsHolonomic K σ M) :
    Module.Finite (WeylAlgebra K σ) M := by
  have := hM.isNoetherian; infer_instance

omit [CharZero K] in
/-- Submodules (via injective `WeylAlgebra K σ`-linear maps) of holonomic modules are holonomic. -/
theorem IsHolonomic.of_injective {N : Type*} [AddCommGroup N] [Module K N]
    [Module (WeylAlgebra K σ) N] [IsScalarTower K (WeylAlgebra K σ) N]
    {ι : N →ₗ[WeylAlgebra K σ] M} (hι : Function.Injective ι) (hM : IsHolonomic K σ M) :
    IsHolonomic K σ N := by
  obtain ⟨Γ, hΓ⟩ := (isHolonomic_iff K σ M).mp hM
  obtain ⟨hΓ, htop, hfin, C, k₀, hbound⟩ := (isHolonomicFiltration_iff K σ Γ).mp hΓ
  let ΓN : ℕ → Submodule K N := fun k ↦ (Γ k).comap (ι.restrictScalars K)
  let emb : ∀ k, ΓN k →ₗ[K] Γ k := fun k ↦
    { toFun := fun x ↦ ⟨ι x.val, x.property⟩
      map_add' := fun x y ↦ Subtype.ext (map_add ι x.val y.val)
      map_smul' := fun r x ↦ Subtype.ext ((ι.restrictScalars K).map_smul r x.val) }
  have hemb : ∀ k, Function.Injective (emb k) := fun k _ _ hxy ↦
    Subtype.ext (hι (congrArg Subtype.val hxy))
  have hfinN : ∀ k, Module.Finite K (ΓN k) := fun k ↦ Module.Finite.of_injective (emb k) (hemb k)
  refine (isHolonomic_iff K σ N).mpr ⟨ΓN, (isHolonomicFiltration_iff K σ ΓN).mpr
    ⟨isBernsteinFiltration_comap ι hΓ, eq_top_iff.mpr fun x _ ↦ ?_, hfinN, C, k₀,
      fun k hk ↦ (LinearMap.finrank_le_finrank_of_injective (hemb k)).trans (hbound k hk)⟩⟩
  obtain ⟨k, hk⟩ := mem_iSup_monotone_nat hΓ.mono htop (ι x)
  exact Submodule.mem_iSup_of_mem k hk

omit [CharZero K] in
/-- Quotients (via surjective `WeylAlgebra K σ`-linear maps) of holonomic modules are holonomic. -/
theorem IsHolonomic.of_surjective {Q : Type*} [AddCommGroup Q] [Module K Q]
    [Module (WeylAlgebra K σ) Q] [IsScalarTower K (WeylAlgebra K σ) Q]
    {π : M →ₗ[WeylAlgebra K σ] Q} (hπ : Function.Surjective π) (hM : IsHolonomic K σ M) :
    IsHolonomic K σ Q := by
  obtain ⟨Γ, hΓ⟩ := (isHolonomic_iff K σ M).mp hM
  obtain ⟨hΓ, htop, hfin, C, k₀, hbound⟩ := (isHolonomicFiltration_iff K σ Γ).mp hΓ
  let ΓQ : ℕ → Submodule K Q := fun k ↦ (Γ k).map (π.restrictScalars K)
  have hfinQ : ∀ k, Module.Finite K (ΓQ k) := fun k ↦ Module.Finite.map (Γ k) (π.restrictScalars K)
  refine (isHolonomic_iff K σ Q).mpr ⟨ΓQ, (isHolonomicFiltration_iff K σ ΓQ).mpr
    ⟨isBernsteinFiltration_map π hΓ, eq_top_iff.mpr fun q _ ↦ ?_, hfinQ, C, k₀,
      fun k hk ↦ ?_⟩⟩
  · obtain ⟨m, rfl⟩ := hπ q
    obtain ⟨k, hk⟩ := mem_iSup_monotone_nat hΓ.mono htop m
    exact Submodule.mem_iSup_of_mem k ⟨m, hk, rfl⟩
  · let sur : Γ k →ₗ[K] ΓQ k := (π.restrictScalars K).restrict (fun x hx ↦ ⟨x, hx, rfl⟩)
    have hsur : Function.Surjective sur := by rintro ⟨_, ⟨x, hx, rfl⟩⟩; exact ⟨⟨x, hx⟩, rfl⟩
    exact (LinearMap.finrank_le_finrank_of_surjective hsur).trans (hbound k hk)

omit [CharZero K] [Fintype σ] in
private lemma of_mul_graded_apply {p q : ℕ}
    (x : Algebra.Filtration.GradedPiece (bernsteinFiltration K σ) p)
    (w : Algebra.Filtration.AssociatedGraded (bernsteinFiltration K σ)) :
    (DirectSum.of _ p x * w) (p + q) =
      Algebra.Filtration.gradedMul (bernsteinFiltration K σ) p q x (w q) := by
  induction w using DirectSum.induction_on with
  | zero => simp
  | add _ _ h₁ h₂ => rw [mul_add, DirectSum.add_apply, DirectSum.add_apply, map_add, h₁, h₂]
  | of r z =>
    rw [DirectSum.of_mul_of]
    by_cases hrq : r = q
    · subst hrq; rw [DirectSum.of_eq_same, DirectSum.of_eq_same]; rfl
    · rw [DirectSum.of_eq_of_ne _ _ _ (by omega),
        DirectSum.of_eq_of_ne _ _ _ (Ne.symm hrq), map_zero]

omit [CharZero K] [Fintype σ] in
private lemma of_mul_graded_apply_lt {p k : ℕ} (hk : k < p)
    (x : Algebra.Filtration.GradedPiece (bernsteinFiltration K σ) p)
    (w : Algebra.Filtration.AssociatedGraded (bernsteinFiltration K σ)) :
    (DirectSum.of _ p x * w) k = 0 := by
  induction w using DirectSum.induction_on with
  | zero => simp
  | add _ _ h₁ h₂ => rw [mul_add, DirectSum.add_apply, h₁, h₂, add_zero]
  | of r _ => rw [DirectSum.of_mul_of]; exact DirectSum.of_eq_of_ne _ _ _ (by omega)

omit [Fintype σ] in
private lemma exists_shift_domination_standard_sub [Finite σ]
    {ι_idx : Type*} [Finite ι_idx] (y : ι_idx → M) (S : Submodule (WeylAlgebra K σ) M)
    {Ψ : ℕ → Submodule K M} (hΨ : IsBernsteinFiltration K σ Ψ)
    (hΨ_exh : ∀ z ∈ S, ∃ k : ℕ, z ∈ Ψ k) :
    let L : ℕ → Submodule K M := fun k ↦
      ⨆ j : ι_idx, (bernsteinFiltration K σ k).map
        ((LinearMap.toSpanSingleton (WeylAlgebra K σ) M (y j)).restrictScalars K)
    ∃ d₁ : ℕ, ∀ k : ℕ, L k ⊓ S.restrictScalars K ≤ Ψ (k + d₁) := by
  cases nonempty_fintype ι_idx
  classical
  intro L
  set G := Algebra.Filtration.AssociatedGraded (bernsteinFiltration K σ)
  let evalY := stdGenEval (K := K) σ y
  have hL_eq : ∀ k : ℕ, L k = LinearMap.range (evalY k) := range_stdGenEval σ y
  let symTuple : ∀ k : ℕ, (ι_idx → bernsteinFiltration K σ k) → (ι_idx → G) :=
    fun k P j ↦ Algebra.Filtration.symbol (bernsteinFiltration K σ) k (P j)
  let U_le : ℕ → Submodule G (ι_idx → G) := fun N ↦
    Submodule.span G {u | ∃ (m : ℕ) (_ : m ≤ N) (P : ι_idx → bernsteinFiltration K σ m),
      evalY m P ∈ S ∧ u = symTuple m P}
  have hU_mono : Monotone U_le := fun _ _ h12 ↦
    Submodule.span_mono fun _ ⟨m, hm, P, hPS, hu⟩ ↦ ⟨m, hm.trans h12, P, hPS, hu⟩
  obtain ⟨N₀, hN₀⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian G (ι_idx → G)) ⟨U_le, hU_mono⟩
  have hex_dm : ∀ m : ℕ, ∃ dm : ℕ, ∀ P : ι_idx → bernsteinFiltration K σ m,
      evalY m P ∈ S → evalY m P ∈ Ψ dm := fun m ↦ by
    let K_m : Submodule K (ι_idx → bernsteinFiltration K σ m) :=
      (S.restrictScalars K).comap (evalY m)
    obtain ⟨B_m, hB_m⟩ := Module.Finite.fg_top (R := K) (M := K_m)
    choose db hdb using fun b : B_m ↦ hΨ_exh (evalY m b.val.val) b.val.property
    refine ⟨Finset.univ.sup db, fun P hPS ↦ ?_⟩
    have hP_in : (⟨P, hPS⟩ : K_m) ∈ (⊤ : Submodule K K_m) := Submodule.mem_top
    rw [← hB_m] at hP_in
    exact Submodule.span_induction (p := fun Q _ ↦ evalY m Q.val ∈ Ψ (Finset.univ.sup db))
      (fun Q hQ ↦ hΨ.mono (Finset.le_sup (f := db) (Finset.mem_univ ⟨Q, hQ⟩)) (hdb ⟨Q, hQ⟩))
      (by rw [Submodule.coe_zero, map_zero]; exact zero_mem _)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [Submodule.coe_add, map_add]; exact add_mem h₁ h₂)
      (fun r _ _ hQ ↦ by rw [SetLike.val_smul, map_smul]; exact (Ψ _).smul_mem r hQ) hP_in
  choose dm hdm using hex_dm
  let d₁ : ℕ := (Finset.range (N₀ + 1)).sup dm
  have hgood_span : ∀ w ∈ U_le N₀, ∀ q : ℕ,
      ∃ R : ι_idx → bernsteinFiltration K σ q,
        evalY q R ∈ S ∧ evalY q R ∈ Ψ (q + d₁) ∧
        ∀ j : ι_idx, w j q =
          Algebra.Filtration.principalSymbol (bernsteinFiltration K σ) q (R j) := by
    intro w hw
    refine Submodule.span_induction
      (p := fun w _ ↦ ∀ q : ℕ, ∃ R : ι_idx → bernsteinFiltration K σ q,
        evalY q R ∈ S ∧ evalY q R ∈ Ψ (q + d₁) ∧
        ∀ j : ι_idx, w j q =
          Algebra.Filtration.principalSymbol (bernsteinFiltration K σ) q (R j))
      ?_ (fun _ ↦ ⟨0, by rw [map_zero]; exact S.zero_mem, by rw [map_zero]; exact zero_mem _,
        fun _ ↦ by simp⟩)
      (fun _ _ _ _ ih₁ ih₂ q ↦ by
        obtain ⟨R₁, hR₁S, hR₁Ψ, hR₁⟩ := ih₁ q; obtain ⟨R₂, hR₂S, hR₂Ψ, hR₂⟩ := ih₂ q
        refine ⟨R₁ + R₂, by rw [map_add]; exact S.add_mem hR₁S hR₂S,
          by rw [map_add]; exact add_mem hR₁Ψ hR₂Ψ, fun j ↦ ?_⟩
        rw [Pi.add_apply, DirectSum.add_apply, hR₁ j, hR₂ j, ← map_add]; rfl)
      (fun g w _ ih ↦ ?_) hw
    · rintro _ ⟨m, hmN₀, P, hPS, rfl⟩ q
      by_cases hmq : m = q
      · subst hmq
        have hdm_le : dm m ≤ m + d₁ :=
          (Finset.le_sup (f := dm) (Finset.mem_range.mpr (Nat.lt_succ_of_le hmN₀))).trans
            (Nat.le_add_left d₁ m)
        refine ⟨P, hPS, hΨ.mono hdm_le (hdm m P hPS), fun j ↦ ?_⟩
        change (Algebra.Filtration.symbol (bernsteinFiltration K σ) m (P j)) m = _
        rw [Algebra.Filtration.symbol_def, LinearMap.comp_apply, DirectSum.lof_eq_of,
          DirectSum.of_eq_same]
      · refine ⟨0, by rw [map_zero]; exact S.zero_mem, by rw [map_zero]; exact zero_mem _,
          fun j ↦ ?_⟩
        simp only [symTuple, Algebra.Filtration.symbol_def, LinearMap.comp_apply,
          DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hmq), Pi.zero_apply, map_zero]
    · induction g using DirectSum.induction_on with
      | zero =>
        exact fun _ ↦ ⟨0, by rw [map_zero]; exact S.zero_mem, by rw [map_zero]; exact zero_mem _,
          fun _ ↦ by simp⟩
      | add _ _ ihg₁ ihg₂ =>
        intro q; obtain ⟨R₁, hR₁S, hR₁Ψ, hR₁⟩ := ihg₁ q; obtain ⟨R₂, hR₂S, hR₂Ψ, hR₂⟩ := ihg₂ q
        refine ⟨R₁ + R₂, by rw [map_add]; exact S.add_mem hR₁S hR₂S,
          by rw [map_add]; exact add_mem hR₁Ψ hR₂Ψ, fun j ↦ ?_⟩
        rw [add_smul, Pi.add_apply, DirectSum.add_apply, hR₁ j, hR₂ j, ← map_add]; rfl
      | of p x =>
        obtain ⟨a, rfl⟩ :=
          Algebra.Filtration.principalSymbol_surjective (bernsteinFiltration K σ) p x
        intro q; rcases lt_or_ge q p with hlt | hge
        · refine ⟨0, by rw [map_zero]; exact S.zero_mem, by rw [map_zero]; exact zero_mem _,
            fun j ↦ ?_⟩
          rw [Pi.zero_apply, map_zero]; exact of_mul_graded_apply_lt hlt _ (w j)
        · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hge
          obtain ⟨R, hRS, hRΨ, hR⟩ := ih r
          let aR : ι_idx → bernsteinFiltration K σ (p + r) := fun j ↦
            ⟨a.val * (R j).val, SetLike.mul_mem_graded a.property (R j).property⟩
          have haeval : evalY (p + r) aR = a.val • evalY r R := by
            simp only [evalY, stdGenEval_apply, Finset.smul_sum, aR]
            exact Finset.sum_congr rfl fun j _ ↦ mul_smul a.val (R j).val (y j)
          refine ⟨aR, haeval ▸ S.smul_mem a.val hRS, ?_, fun j ↦ ?_⟩
          · rw [haeval, show p + r + d₁ = p + (r + d₁) by omega]; exact hΨ.smul_mem a.property hRΨ
          · change (DirectSum.of (Algebra.Filtration.GradedPiece (bernsteinFiltration K σ)) p
              (Algebra.Filtration.principalSymbol (bernsteinFiltration K σ) p a) * w j) (p + r) = _
            rw [of_mul_graded_apply, hR j, Algebra.Filtration.gradedMul_principalSymbol]
  refine ⟨d₁, fun k ↦ ?_⟩
  suffices hstep : ∀ (k : ℕ) (P : ι_idx → bernsteinFiltration K σ k),
      evalY k P ∈ S → evalY k P ∈ Ψ (k + d₁) by
    rintro z ⟨hzL, hzS⟩; rw [hL_eq k] at hzL; rcases hzL with ⟨P, rfl⟩; exact hstep k P hzS
  intro k; induction k with
  | zero =>
    intro P hPS
    have h0_le : dm 0 ≤ d₁ := Finset.le_sup (f := dm) (Finset.mem_range.mpr (Nat.zero_lt_succ N₀))
    simpa only [zero_add] using hΨ.mono h0_le (hdm 0 P hPS)
  | succ k ih =>
    intro P hPS
    have hmem_span : symTuple (k + 1) P ∈ U_le N₀ := by
      have hmem : symTuple (k + 1) P ∈ U_le (max N₀ (k + 1)) :=
        Submodule.subset_span ⟨k + 1, le_max_right N₀ (k + 1), P, hPS, rfl⟩
      have heq_U : U_le N₀ = U_le (max N₀ (k + 1)) :=
        hN₀ (max N₀ (k + 1)) (le_max_left N₀ (k + 1))
      rwa [← heq_U] at hmem
    obtain ⟨R, hRS, hRΨ, hR⟩ := hgood_span (symTuple (k + 1) P) hmem_span (k + 1)
    have hdiff_prev : ∀ j : ι_idx, (P j).val - (R j).val ∈ bernsteinFiltration K σ k := fun j ↦ by
      have hj := hR j
      simp only [symTuple, Algebra.Filtration.symbol_def, LinearMap.comp_apply,
        DirectSum.lof_eq_of, DirectSum.of_eq_same] at hj
      rwa [← sub_eq_zero, ← map_sub, Algebra.Filtration.principalSymbol_eq_zero_iff,
        Algebra.Filtration.prev_succ] at hj
    let D_k : ι_idx → bernsteinFiltration K σ k := fun j ↦ ⟨(P j).val - (R j).val, hdiff_prev j⟩
    have heval_diff : evalY k D_k = evalY (k + 1) P - evalY (k + 1) R := by
      simp only [evalY, stdGenEval_apply, D_k]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ sub_smul (P j).val (R j).val (y j)
    have hD_Ψ : evalY k D_k ∈ Ψ (k + d₁) := ih D_k (heval_diff ▸ S.sub_mem hPS hRS)
    rw [show evalY (k + 1) P = evalY k D_k + evalY (k + 1) R by rw [heval_diff, sub_add_cancel]]
    exact add_mem (hΨ.mono (by omega) hD_Ψ) hRΨ

/-- **Abelian closure of holonomic modules under short exact sequences**: for an exact sequence
`0 → N →[ι] M →[π] Q → 0` of left `WeylAlgebra K σ`-modules (`Function.Injective ι`,
`Function.Surjective π`, `Function.Exact ι π`), `M` is holonomic if and only if both `N` and `Q`
are holonomic. -/
theorem isHolonomic_iff_of_shortExact
    {N Q : Type*} [AddCommGroup N] [Module K N] [Module (WeylAlgebra K σ) N]
    [IsScalarTower K (WeylAlgebra K σ) N]
    [AddCommGroup Q] [Module K Q] [Module (WeylAlgebra K σ) Q]
    [IsScalarTower K (WeylAlgebra K σ) Q]
    {ι : N →ₗ[WeylAlgebra K σ] M} {π : M →ₗ[WeylAlgebra K σ] Q}
    (hι : Function.Injective ι) (hπ : Function.Surjective π) (hexact : Function.Exact ι π) :
    IsHolonomic K σ M ↔ IsHolonomic K σ N ∧ IsHolonomic K σ Q := by
  refine ⟨fun hM ↦ ⟨hM.of_injective hι, hM.of_surjective hπ⟩, fun ⟨hN, hQ⟩ ↦ ?_⟩
  classical
  have hQ_fg : (⊤ : Submodule (WeylAlgebra K σ) Q).FG :=
    have := hQ.moduleFinite; Module.Finite.fg_top (R := WeylAlgebra K σ) (M := Q)
  obtain ⟨sQ, hsQ⟩ := hQ_fg
  choose y hy using fun q : sQ ↦ hπ q.val
  obtain ⟨ΓN, hΓN⟩ := (isHolonomic_iff K σ N).mp hN
  obtain ⟨hΓN, htopN, hfinN, CN, kN, hbN⟩ := (isHolonomicFiltration_iff K σ ΓN).mp hΓN
  obtain ⟨ΓQ, hΓQ⟩ := (isHolonomic_iff K σ Q).mp hQ
  obtain ⟨hΓQ, htopQ, hfinQ, CQ, kQ, hbQ⟩ := (isHolonomicFiltration_iff K σ ΓQ).mp hΓQ
  choose dq hdq using fun q : sQ ↦ mem_iSup_monotone_nat hΓQ.mono htopQ (π (y q))
  let d₀ : ℕ := Finset.univ.sup dq
  have hy_d₀ : ∀ q : sQ, π (y q) ∈ ΓQ d₀ := fun q ↦
    hΓQ.mono (Finset.le_sup (f := dq) (Finset.mem_univ q)) (hdq q)
  let spanY : sQ → WeylAlgebra K σ →ₗ[K] M := fun q ↦
    (LinearMap.toSpanSingleton (WeylAlgebra K σ) M (y q)).restrictScalars K
  let L : ℕ → Submodule K M := fun k ↦ ⨆ q : sQ, (bernsteinFiltration K σ k).map (spanY q)
  have hL_bern : IsBernsteinFiltration K σ L :=
    (isBernsteinFiltration_iff K σ L).mpr
      ⟨fun _ _ hkl ↦ iSup_mono fun _ ↦ Submodule.map_mono (bernsteinFiltration_mono hkl),
      fun _ _ a ha m hm ↦ by
        induction hm using Submodule.iSup_induction' with
        | mem j _ hz =>
          rcases hz with ⟨b, hb, rfl⟩
          exact Submodule.mem_iSup_of_mem j
            ⟨a * b, SetLike.mul_mem_graded ha hb, mul_smul a b (y j)⟩
        | zero => simp
        | add _ _ _ _ hx hy => rw [smul_add]; exact add_mem hx hy⟩
  let Ψ : ℕ → Submodule K M := fun k ↦ (ΓN k).map (ι.restrictScalars K)
  have hΨ_bern : IsBernsteinFiltration K σ Ψ := isBernsteinFiltration_map ι hΓN
  have hΨ_exh : ∀ z ∈ LinearMap.ker π, ∃ k : ℕ, z ∈ Ψ k := fun z hz ↦ by
    obtain ⟨x, rfl⟩ := (hexact z).mp (LinearMap.mem_ker.mp hz)
    obtain ⟨k, hk⟩ := mem_iSup_monotone_nat hΓN.mono htopN x
    exact ⟨k, x, hk, rfl⟩
  obtain ⟨d₁, hd₁⟩ := exists_shift_domination_standard_sub y (LinearMap.ker π) hΨ_bern hΨ_exh
  let ΓM : ℕ → Submodule K M := fun k ↦ Ψ k ⊔ L k
  have hΓM_bern : IsBernsteinFiltration K σ ΓM :=
    (isBernsteinFiltration_iff K σ ΓM).mpr
      ⟨fun _ _ hkl ↦ sup_le_sup (hΨ_bern.mono hkl) (hL_bern.mono hkl), fun _ _ a ha m hm ↦ by
      rcases Submodule.mem_sup.mp hm with ⟨m₁, hm₁, m₂, hm₂, rfl⟩; rw [smul_add]
      exact Submodule.mem_sup.mpr ⟨a • m₁, hΨ_bern.smul_mem ha hm₁, a • m₂, hL_bern.smul_mem ha hm₂,
        rfl⟩⟩
  have hΓM_exh : (⨆ k : ℕ, ΓM k) = ⊤ := eq_top_iff.mpr fun m _ ↦ by
    have hπm : π m ∈ (⊤ : Submodule (WeylAlgebra K σ) Q) := Submodule.mem_top
    rw [← hsQ, Finsupp.mem_span_iff_linearCombination] at hπm; obtain ⟨c, hc⟩ := hπm
    choose dc hdc using fun q : sQ ↦ Algebra.Filtration.exists_mem (bernsteinFiltration K σ) (c q)
    let k₁ := Finset.univ.sup dc
    let m' : M := ∑ q : sQ, c q • y q
    have hm'_L : m' ∈ L k₁ := Submodule.sum_mem _ fun q _ ↦ Submodule.mem_iSup_of_mem q
      ⟨c q, bernsteinFiltration_mono (Finset.le_sup (f := dc) (Finset.mem_univ q)) (hdc q), rfl⟩
    have hπm' : π m' = π m := by
      simp only [m', map_sum, LinearMap.map_smul, hy]
      rw [← hc, Finsupp.linearCombination_apply]
      exact (Finsupp.sum_fintype c (fun i a ↦ a • (i : Q)) (fun _ ↦ zero_smul _ _)).symm
    obtain ⟨k₂, hk₂⟩ := hΨ_exh (m - m') (by rw [LinearMap.mem_ker, map_sub, hπm', sub_self])
    refine Submodule.mem_iSup_of_mem (max k₁ k₂) ?_
    rw [show m = (m - m') + m' from (sub_add_cancel m m').symm]
    exact Submodule.mem_sup.mpr ⟨m - m', hΨ_bern.mono (le_max_right k₁ k₂) hk₂, m',
      hL_bern.mono (le_max_left k₁ k₂) hm'_L, rfl⟩
  have hL_fin : ∀ k, Module.Finite K (L k) := fun k ↦ by
    rw [show L k = LinearMap.range (stdGenEval (K := K) σ y k) from range_stdGenEval σ y k]
    exact Module.Finite.range _
  have hΨ_fin : ∀ k, Module.Finite K (Ψ k) := fun k ↦ Module.Finite.map (ΓN k) _
  have hΓM_fin : ∀ k, Module.Finite K (ΓM k) := fun k ↦
    Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp (hΨ_fin k)).sup
      (Module.Finite.iff_fg.mp (hL_fin k)))
  set n := Fintype.card σ
  refine (isHolonomic_iff K σ M).mpr ⟨ΓM, (isHolonomicFiltration_iff K σ ΓM).mpr
    ⟨hΓM_bern, hΓM_exh, hΓM_fin, CQ * (d₀ + 1) ^ n + CN * (d₁ + 1) ^ n,
      max (max kN kQ) 1, fun k hk ↦ ?_⟩⟩
  have hkN : kN ≤ k + d₁ := by
    have : kN ≤ max (max kN kQ) 1 := (le_max_left kN kQ).trans (le_max_left _ 1); omega
  have hkQ : kQ ≤ k + d₀ := by
    have : kQ ≤ max (max kN kQ) 1 := (le_max_right kN kQ).trans (le_max_left _ 1); omega
  have hk1 : 1 ≤ k := (le_max_right _ _).trans hk
  let resπ : ΓM k →ₗ[K] Q := (π.restrictScalars K).domRestrict (ΓM k)
  have hrn := LinearMap.finrank_range_add_finrank_ker resπ
  have hL_π : ∀ z₂ ∈ L k, π z₂ ∈ ΓQ (k + d₀) := fun z₂ hz₂ ↦ by
    induction hz₂ using Submodule.iSup_induction' with
    | mem q _ hw =>
      rcases hw with ⟨P, hP, rfl⟩; change π (P • y q) ∈ ΓQ (k + d₀); rw [π.map_smul]
      exact hΓQ.smul_mem hP (hy_d₀ q)
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
  have hrange_le : LinearMap.range resπ ≤ ΓQ (k + d₀) := by
    rintro _ ⟨⟨z, hz⟩, rfl⟩
    rcases Submodule.mem_sup.mp hz with ⟨z₁, ⟨x, _, rfl⟩, z₂, hz₂, rfl⟩
    change π (ι x + z₂) ∈ ΓQ (k + d₀)
    rw [map_add, hexact.apply_apply_eq_zero x, zero_add]; exact hL_π z₂ hz₂
  have hker_le : (LinearMap.ker resπ).map (ΓM k).subtype ≤ Ψ (k + d₁) := by
    rintro _ ⟨⟨z, hz⟩, hkz, rfl⟩
    have hπz : z ∈ LinearMap.ker π := LinearMap.mem_ker.mp hkz
    rcases Submodule.mem_sup.mp hz with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
    have hz₁_ker : z₁ ∈ LinearMap.ker π := by
      rcases hz₁ with ⟨x, _, rfl⟩; exact LinearMap.mem_ker.mpr (hexact.apply_apply_eq_zero x)
    have hz₂_ker : z₂ ∈ LinearMap.ker π := by
      simpa only [add_sub_cancel_left] using (LinearMap.ker π).sub_mem hπz hz₁_ker
    exact add_mem (hΨ_bern.mono (Nat.le_add_right k d₁) hz₁) (hd₁ k ⟨hz₂, hz₂_ker⟩)
  have hdim_ker : Module.finrank K (LinearMap.ker resπ) ≤ Module.finrank K (ΓN (k + d₁)) := by
    have hmap_eq := ((LinearMap.ker resπ).equivMapOfInjective (ΓM k).subtype
      (Submodule.injective_subtype _)).symm.finrank_eq
    let sur : ΓN (k + d₁) →ₗ[K] Ψ (k + d₁) :=
      (ι.restrictScalars K).restrict (fun x hx ↦ ⟨x, hx, rfl⟩)
    have hsur : Function.Surjective sur := by rintro ⟨_, ⟨x, hx, rfl⟩⟩; exact ⟨⟨x, hx⟩, rfl⟩
    exact hmap_eq.symm.le.trans ((Submodule.finrank_mono hker_le).trans
      (LinearMap.finrank_le_finrank_of_surjective hsur))
  have hkd₀ : k + d₀ + 1 ≤ (d₀ + 1) * (k + 1) := by nlinarith
  have hkd₁ : k + d₁ + 1 ≤ (d₁ + 1) * (k + 1) := by nlinarith
  have h1 : Module.finrank K (ΓQ (k + d₀)) ≤ CQ * (d₀ + 1) ^ n * (k + 1) ^ n :=
    (hbQ (k + d₀) hkQ).trans
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hkd₀ n)).trans_eq (by rw [mul_pow, mul_assoc]))
  have h2 : Module.finrank K (ΓN (k + d₁)) ≤ CN * (d₁ + 1) ^ n * (k + 1) ^ n :=
    (hbN (k + d₁) hkN).trans
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hkd₁ n)).trans_eq (by rw [mul_pow, mul_assoc]))
  calc
    Module.finrank K (ΓM k)
      = Module.finrank K (LinearMap.range resπ) + Module.finrank K (LinearMap.ker resπ) := hrn.symm
    _ ≤ CQ * (d₀ + 1) ^ n * (k + 1) ^ n + CN * (d₁ + 1) ^ n * (k + 1) ^ n :=
      add_le_add ((Submodule.finrank_mono hrange_le).trans h1) (hdim_ker.trans h2)
    _ = (CQ * (d₀ + 1) ^ n + CN * (d₁ + 1) ^ n) * (k + 1) ^ n := (add_mul _ _ _).symm

end ChainBoundAndAbelianClosure

end WeylAlgebra
