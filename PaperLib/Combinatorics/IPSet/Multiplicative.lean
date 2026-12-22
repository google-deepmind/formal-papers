module

public import PaperLib.Combinatorics.IPSet.Basic

/-!
# Multiplicative and Injective-Sequence `IP` Families, Right Extensions, and Prefix Exhaustion

This module develops bounded ordered finite products `Hindman.FPFin`, right-extension (`Fin.snoc`)
and prefix-exhaustion characterizations for both `FPFin`/`FP` and `FSFin`/`FS`, the multiplicative
$\mathrm{IP}$, $\mathrm{IP}_r$, $\mathrm{IP}^*$, and $\mathrm{IP}_r^*$ set families on arbitrary
semigroups together with the proper multiplicative Hindman filter `Set.mulIPStarFilter`, and the
injective-sequence multiplicative $\mathrm{IP}$ and $\mathrm{IP}^*$ families on `ℕ+`:

1. **Bounded ordered finite products (`Hindman.FPFin`)**: Inductive relation on `Fin r → S` for any
   `[Semigroup S]`, structural transport via `Additive`/`Multiplicative`, finiteness of
   `{s | FPFin x s}` and `{s | FSFin x s}`, `Fin.snoc` decomposition, prefix exhaustion of infinite
   `FP` and `FS` streams, and nonempty `Finset`-product characterizations on `[CommMonoid M]` and
   `ℕ+`.
2. **Multiplicative `IP`, `IP_r`, `IP*`, and `IP_r*` families (`Set`)**: `Set.IsMulIPSet`,
   `Set.IsMulIPrSet`, `Set.IsMulIPStar`, `Set.IsMulIPrStar`, hierarchy inclusions, Hindman
   partition regularity, finite intersection closure, and `Set.mulIPStarFilter`.
3. **Injective-sequence multiplicative `IP` and `IP*` families on `ℕ+` (`Set`)**:
   `Set.IsInjMulIPSet`, `Set.IsInjMulIPStar`, upward closure, comparison with unrestricted
   multiplicative families, and the strict-monotonicity (`x_n ≥ 2`) characterization
   `Set.isInjMulIPSet_iff_exists_strictMono`.

## Main declarations

- `Hindman.FPFin`, `Hindman.not_fpFin_zero`, `Hindman.FPFin.singleton`, `Hindman.FPFin.castLE`,
  `Hindman.FPFin.toFP`, `Hindman.FP.map`, `Hindman.FPFin.map`, `Hindman.finite_setOf_fpFin`,
  `Hindman.finite_setOf_fsFin`, `Hindman.fpFin_snoc_iff`, `Hindman.fsFin_snoc_iff`,
  `Hindman.fp_iff_exists_fpFin`, `Hindman.fs_iff_exists_fsFin`,
  `Hindman.fp_iff_exists_finsetProd`, `Hindman.fpFin_iff_exists_finsetProd`,
  `Hindman.fp_pnat_iff_exists_finsetProd`, `Hindman.fpFin_pnat_iff_exists_finsetProd`.
- `Set.IsMulIPSet`, `Set.IsMulIPrSet`, `Set.IsMulIPStar`, `Set.IsMulIPrStar`,
  `Set.IsMulIPSet.isMulIPrSet`, `Set.IsMulIPrStar.isMulIPStar`,
  `Set.hasRamseyProperty_setOf_isMulIPSet`, `Set.IsMulIPStar.inter`,
  `Set.IsMulIPStar.biInter_finset`, `Set.mulIPStarFilter`, `Set.mulIPStarFilter_neBot`.
- `Set.IsInjMulIPSet`, `Set.IsInjMulIPStar`, `Set.IsInjMulIPSet.isMulIPSet`,
  `Set.IsMulIPStar.isInjMulIPStar`, `Set.isInjMulIPSet_iff_exists_strictMono`.

## References

* Pintu Debnath, Sayan Goswami, *Combined exponential patterns in multiplicative $IP^{\star}$
  sets*, arXiv:2310.18873 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

/-! ### 1. Bounded ordered finite products, right extensions, and prefix exhaustion -/

namespace Hindman

section Semigroup

variable {S T : Type*} [Semigroup S] [Semigroup T]

/-- `FPFin x s` means that `s` is a nonempty ordered finite product of elements of the finite tuple
`x : Fin r → S` in a semigroup `S` (without requiring `1`). -/
@[to_additive existing FSFin]
inductive FPFin : {r : ℕ} → (Fin r → S) → S → Prop
  | head {r : ℕ} (x : Fin (r + 1) → S) : FPFin x (x 0)
  | of_tail {r : ℕ} (x : Fin (r + 1) → S) {s : S} (h : FPFin (Fin.tail x) s) : FPFin x s
  | cons {r : ℕ} (x : Fin (r + 1) → S) {s : S} (h : FPFin (Fin.tail x) s) : FPFin x (x 0 * s)

/-- No element is a nonempty finite product of the empty tuple `Fin 0 → S`. -/
@[to_additive existing not_fsFin_zero, simp]
theorem not_fpFin_zero (x : Fin 0 → S) (s : S) : ¬ FPFin x s := by
  rintro ⟨⟩

/-- Equivalence between `FPFin` on `S` and `FSFin` on `Additive S`. -/
theorem fpFin_iff_fsFin_additive {r : ℕ} {x : Fin r → S} {s : S} :
    FPFin x s ↔ FSFin (fun i ↦ Additive.ofMul (x i)) (Additive.ofMul s) := by
  constructor
  · intro h
    induction h with
    | head x => exact FSFin.head _
    | of_tail x _ ih => exact FSFin.of_tail _ ih
    | cons x _ ih => exact FSFin.cons _ ih
  · induction r generalizing s with
    | zero => intro h; exact False.elim (not_fsFin_zero _ _ h)
    | succ r ih =>
      intro h
      cases h with
      | head => exact FPFin.head x
      | of_tail _ h' => exact FPFin.of_tail x (ih h')
      | cons _ h' => exact FPFin.cons x (ih h')

/-- Equivalence between `FP` on `S` and `FS` on `Additive S`. -/
theorem fp_iff_fs_additive {x : Stream' S} {s : S} :
    FP x s ↔ FS (x.map Additive.ofMul) (Additive.ofMul s) := by
  constructor
  · intro h
    induction h with
    | head a => exact FS.head _
    | of_tail a m _ ih => exact FS.of_tail _ _ ih
    | cons a m _ ih => exact FS.cons _ _ ih
  · generalize hy : x.map Additive.ofMul = y
    generalize ht : Additive.ofMul s = t
    intro h
    induction h generalizing x s with
    | head a =>
      subst hy
      cases ht
      exact FP.head x
    | of_tail a m _ ih =>
      exact FP.of_tail x s (ih (by rw [← hy]; rfl) ht)
    | cons a m _ ih =>
      have hhead : a.head = Additive.ofMul x.head := by rw [← hy]; rfl
      rw [hhead] at ht
      exact (Additive.ofMul.injective ht.symm) ▸
        FP.cons x (Additive.toMul m) (ih (by rw [← hy]; rfl) rfl)

/-- Every single entry `x i` belongs to `FPFin x`. -/
@[to_additive existing]
theorem FPFin.singleton {r : ℕ} (x : Fin r → S) (i : Fin r) : FPFin x (x i) :=
  fpFin_iff_fsFin_additive.mpr (FSFin.singleton (fun j ↦ Additive.ofMul (x j)) i)

/-- Monotonicity of `FPFin` under prefix restriction along `Fin.castLE`. -/
@[to_additive existing]
theorem FPFin.castLE {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) {x : Fin r₂ → S} {s : S}
    (h : FPFin (fun i : Fin r₁ ↦ x (Fin.castLE hle i)) s) : FPFin x s :=
  fpFin_iff_fsFin_additive.mpr (FSFin.castLE hle (fpFin_iff_fsFin_additive.mp h))

/-- Every finite product of the initial `r`-prefix of a stream `x` belongs to `Hindman.FP x`. -/
@[to_additive existing FSFin.toFS]
theorem FPFin.toFP (x : Stream' S) {r : ℕ} {s : S}
    (h : FPFin (fun i : Fin r ↦ x.get i) s) : Hindman.FP x s :=
  fp_iff_fs_additive.mpr ((fpFin_iff_fsFin_additive.mp h).toFS (x.map Additive.ofMul))

/-- Semigroup homomorphisms preserve infinite ordered finite products `Hindman.FP`. -/
@[to_additive existing]
theorem FP.map (f : S →ₙ* T) {x : Stream' S} {s : S} (h : FP x s) :
    FP (x.map f) (f s) := by
  induction h with
  | head a => exact FP.head (a.map f)
  | of_tail a m _ ih => exact FP.of_tail (a.map f) (f m) ih
  | cons a m _ ih => rw [map_mul]; exact FP.cons (a.map f) (f m) ih

/-- Semigroup homomorphisms preserve bounded ordered finite products `Hindman.FPFin`. -/
@[to_additive existing]
theorem FPFin.map (f : S →ₙ* T) {r : ℕ} {x : Fin r → S} {s : S} (h : FPFin x s) :
    FPFin (f ∘ x) (f s) := by
  induction h with
  | head x => exact FPFin.head (f ∘ x)
  | of_tail x _ ih => exact FPFin.of_tail (f ∘ x) ih
  | cons x _ ih => rw [map_mul]; exact FPFin.cons (f ∘ x) ih

private lemma fp_exists_of_map_aux (f : S →ₙ* T) {y : Stream' T} {t : T} (h : FP y t) :
    ∀ (x : Stream' S), y = x.map f → ∃ s : S, FP x s ∧ f s = t := by
  induction h with
  | head b => exact fun x hy ↦ ⟨x.head, FP.head x, by rw [hy]; rfl⟩
  | of_tail b m _ ih =>
    intro x hy
    obtain ⟨s, hs, hfs⟩ := ih x.tail (by rw [hy]; rfl)
    exact ⟨s, FP.of_tail x s hs, hfs⟩
  | cons b m _ ih =>
    intro x hy
    obtain ⟨s, hs, hfs⟩ := ih x.tail (by rw [hy]; rfl)
    exact ⟨x.head * s, FP.cons x s hs, by rw [map_mul, hfs, hy]; rfl⟩

private lemma fpFin_exists_of_map_aux (f : S →ₙ* T) {r : ℕ} {y : Fin r → T} {t : T}
    (h : FPFin y t) : ∀ (x : Fin r → S), y = f ∘ x → ∃ s : S, FPFin x s ∧ f s = t := by
  induction h with
  | head y => exact fun x hy ↦ ⟨x 0, FPFin.head x, by rw [hy]; rfl⟩
  | of_tail y _ ih =>
    intro x hy
    obtain ⟨s, hs, hfs⟩ := ih (Fin.tail x) (by rw [hy]; rfl)
    exact ⟨s, FPFin.of_tail x hs, hfs⟩
  | cons y _ ih =>
    intro x hy
    obtain ⟨s, hs, hfs⟩ := ih (Fin.tail x) (by rw [hy]; rfl)
    exact ⟨x 0 * s, FPFin.cons x hs, by rw [map_mul, hfs, hy]; rfl⟩

/-- The set `{s : S | FPFin x s}` of bounded ordered finite products of any `r`-tuple `x` is
finite. -/
@[to_additive finite_setOf_fsFin
  /-- The set `{s : S | FSFin x s}` of bounded ordered finite sums of any `r`-tuple `x` is
  finite. -/]
theorem finite_setOf_fpFin {r : ℕ} (x : Fin r → S) : ({s : S | FPFin x s}).Finite := by
  induction r with
  | zero =>
    have hempty : {s : S | FPFin x s} = ∅ := by ext s; simp
    rw [hempty]
    exact Set.finite_empty
  | succ r ih =>
    have hsub : {s : S | FPFin x s} ⊆
        {x 0} ∪ {s : S | FPFin (Fin.tail x) s} ∪
          ((x 0 * ·) '' {s : S | FPFin (Fin.tail x) s}) := by
      intro s hs
      cases hs with
      | head => exact Or.inl (Or.inl rfl)
      | of_tail _ h => exact Or.inl (Or.inr h)
      | cons _ h => exact Or.inr ⟨_, h, rfl⟩
    exact (((Set.finite_singleton (x 0)).union (ih (Fin.tail x))).union
      ((ih (Fin.tail x)).image (x 0 * ·))).subset hsub

private lemma tail_snoc_succ {α : Type*} {r : ℕ} (x : Fin (r + 1) → α) (a : α) :
    Fin.tail (Fin.snoc (α := fun _ ↦ α) x a) = Fin.snoc (α := fun _ ↦ α) (Fin.tail x) a := by
  funext i
  refine i.lastCases ?_ fun j ↦ ?_
  · change Fin.snoc (α := fun _ ↦ α) x a (Fin.last (r + 1)) =
      Fin.snoc (α := fun _ ↦ α) (Fin.tail x) a (Fin.last r)
    rw [Fin.snoc_last, Fin.snoc_last]
  · change Fin.snoc (α := fun _ ↦ α) x a j.castSucc.succ =
      Fin.snoc (α := fun _ ↦ α) (Fin.tail x) a j.castSucc
    have hidx : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
    rw [hidx, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.tail]

/-- Right-extension (`Fin.snoc`) characterization of `FPFin`: the finite products of
`(x_0, ..., x_{r-1}, a)` are `a`, elements of `FPFin x`, and products `s * a` for `s` in
`FPFin x`. -/
@[to_additive fsFin_snoc_iff
  /-- Right-extension (`Fin.snoc`) characterization of `FSFin`: the finite sums of
  `(x_0, ..., x_{r-1}, a)` are `a`, elements of `FSFin x`, and sums `s + a` for `s` in
  `FSFin x`. -/]
theorem fpFin_snoc_iff {r : ℕ} {x : Fin r → S} {a m : S} :
    FPFin (Fin.snoc (α := fun _ ↦ S) x a) m ↔
      m = a ∨ FPFin x m ∨ ∃ s : S, FPFin x s ∧ m = s * a := by
  induction r generalizing m with
  | zero =>
    have h0 : Fin.snoc (α := fun _ ↦ S) x a 0 = a :=
      Fin.snoc_last (α := fun _ ↦ S) a x
    constructor
    · intro h
      cases h with
      | head _ => exact Or.inl h0.symm
      | of_tail _ h' => exact False.elim (not_fpFin_zero _ _ h')
      | cons _ h' => exact False.elim (not_fpFin_zero _ _ h')
    · rintro (hm | h | ⟨s, hs, -⟩)
      · rw [hm, ← h0]
        exact FPFin.head (Fin.snoc (α := fun _ ↦ S) x a)
      · exact False.elim (not_fpFin_zero x m h)
      · exact False.elim (not_fpFin_zero x s hs)
  | succ r ih =>
    have h0 : Fin.snoc (α := fun _ ↦ S) x a 0 = x 0 :=
      Fin.snoc_castSucc (α := fun _ ↦ S) a x (0 : Fin (r + 1))
    have htail := tail_snoc_succ x a
    constructor
    · intro h
      cases h with
      | head _ =>
        exact Or.inr (Or.inl (h0 ▸ FPFin.head x))
      | of_tail _ h' =>
        rw [htail, ih] at h'
        rcases h' with hm | hfp | ⟨t, ht, hm⟩
        · exact Or.inl hm
        · exact Or.inr (Or.inl (FPFin.of_tail x hfp))
        · exact Or.inr (Or.inr ⟨t, FPFin.of_tail x ht, hm⟩)
      | @cons _ _ u h' =>
        rw [htail, ih] at h'
        rw [h0]
        rcases h' with hu | hfp | ⟨t, ht, hu⟩
        · rw [hu]
          exact Or.inr (Or.inr ⟨x 0, FPFin.head x, rfl⟩)
        · exact Or.inr (Or.inl (FPFin.cons x hfp))
        · rw [hu]
          exact Or.inr (Or.inr ⟨x 0 * t, FPFin.cons x ht, (mul_assoc (x 0) t a).symm⟩)
    · rintro (hm | hfp | ⟨s, hs, hm⟩)
      · rw [hm]
        refine FPFin.of_tail (Fin.snoc (α := fun _ ↦ S) x a) ?_
        rw [htail, ih]
        exact Or.inl rfl
      · cases hfp with
        | head _ => exact h0.symm ▸ FPFin.head (Fin.snoc (α := fun _ ↦ S) x a)
        | of_tail _ h' =>
          refine FPFin.of_tail (Fin.snoc (α := fun _ ↦ S) x a) ?_
          rw [htail, ih]
          exact Or.inr (Or.inl h')
        | cons _ h' =>
          rw [← h0]
          refine FPFin.cons (Fin.snoc (α := fun _ ↦ S) x a) ?_
          rw [htail, ih]
          exact Or.inr (Or.inl h')
      · rw [hm]
        cases hs with
        | head _ =>
          rw [← h0]
          refine FPFin.cons (Fin.snoc (α := fun _ ↦ S) x a) ?_
          rw [htail, ih]
          exact Or.inl rfl
        | of_tail _ h' =>
          refine FPFin.of_tail (Fin.snoc (α := fun _ ↦ S) x a) ?_
          rw [htail, ih]
          exact Or.inr (Or.inr ⟨_, h', rfl⟩)
        | @cons _ _ t h' =>
          rw [mul_assoc, ← h0]
          refine FPFin.cons (Fin.snoc (α := fun _ ↦ S) x a) ?_
          rw [htail, ih]
          exact Or.inr (Or.inr ⟨t, h', rfl⟩)

/-- Prefix exhaustion of `Hindman.FP`: `FP x m` holds if and only if `FPFin` holds on the initial
`r`-prefix of `x` for some `r : ℕ`. -/
@[to_additive fs_iff_exists_fsFin
  /-- Prefix exhaustion of `Hindman.FS`: `FS x m` holds if and only if `FSFin` holds on the initial
  `r`-prefix of `x` for some `r : ℕ`. -/]
theorem fp_iff_exists_fpFin {x : Stream' S} {m : S} :
    Hindman.FP x m ↔ ∃ r : ℕ, FPFin (fun i : Fin r ↦ x.get i) m := by
  constructor
  · intro h
    induction h with
    | head a =>
      exact ⟨1, FPFin.head (fun i : Fin 1 ↦ a.get i)⟩
    | of_tail a s _ ih =>
      obtain ⟨r, hr⟩ := ih
      exact ⟨r + 1, FPFin.of_tail (fun i : Fin (r + 1) ↦ a.get i) hr⟩
    | cons a s _ ih =>
      obtain ⟨r, hr⟩ := ih
      exact ⟨r + 1, FPFin.cons (fun i : Fin (r + 1) ↦ a.get i) hr⟩
  · rintro ⟨r, hr⟩
    exact hr.toFP x

end Semigroup

section CommMonoid

variable {M : Type*} [CommMonoid M]

/-- In a commutative monoid, `Hindman.FP x m` holds if and only if `m` is the product of `x` over
some nonempty `Finset ℕ`. -/
@[to_additive existing fs_iff_exists_finsetSum]
theorem fp_iff_exists_finsetProd {x : Stream' M} {m : M} :
    Hindman.FP x m ↔ ∃ H : Finset ℕ, H.Nonempty ∧ ∏ t ∈ H, x.get t = m := by
  rw [fp_iff_fs_additive, fs_iff_exists_finsetSum]
  refine exists_congr fun H ↦ and_congr_right fun _ ↦ ?_
  change ∑ t ∈ H, Additive.ofMul (x.get t) = Additive.ofMul m ↔ ∏ t ∈ H, x.get t = m
  rw [← ofMul_prod, Additive.ofMul.injective.eq_iff]

/-- In a commutative monoid, `Hindman.FPFin x m` holds if and only if `m` is the product of `x`
over some nonempty `Finset (Fin r)`. -/
@[to_additive existing fsFin_iff_exists_finsetSum]
theorem fpFin_iff_exists_finsetProd {r : ℕ} {x : Fin r → M} {m : M} :
    Hindman.FPFin x m ↔ ∃ H : Finset (Fin r), H.Nonempty ∧ ∏ t ∈ H, x t = m := by
  rw [fpFin_iff_fsFin_additive, fsFin_iff_exists_finsetSum]
  refine exists_congr fun H ↦ and_congr_right fun _ ↦ ?_
  rw [← ofMul_prod, Additive.ofMul.injective.eq_iff]

end CommMonoid

section PNat

private def coeMulHomPNat : ℕ+ →ₙ* ℕ where
  toFun := PNat.val
  map_mul' _ _ := rfl

/-- In `ℕ+`, `Hindman.FP x m` holds if and only if `(m : ℕ)` is the product of `(x.get · : ℕ)` over
some nonempty `Finset ℕ`. -/
theorem fp_pnat_iff_exists_finsetProd {x : Stream' ℕ+} {m : ℕ+} :
    Hindman.FP x m ↔ ∃ H : Finset ℕ, H.Nonempty ∧ ∏ t ∈ H, (x.get t : ℕ) = (m : ℕ) := by
  have hmap : Hindman.FP x m ↔ Hindman.FP (x.map coeMulHomPNat) (coeMulHomPNat m) := by
    refine ⟨FP.map coeMulHomPNat, fun h ↦ ?_⟩
    obtain ⟨s, hs, hfs⟩ := fp_exists_of_map_aux coeMulHomPNat h x rfl
    exact (PNat.coe_inj.mp hfs) ▸ hs
  rw [hmap, fp_iff_exists_finsetProd]
  rfl

/-- In `ℕ+`, `Hindman.FPFin x m` holds if and only if `(m : ℕ)` is the product of `(x · : ℕ)` over
some nonempty `Finset (Fin r)`. -/
theorem fpFin_pnat_iff_exists_finsetProd {r : ℕ} {x : Fin r → ℕ+} {m : ℕ+} :
    Hindman.FPFin x m ↔ ∃ H : Finset (Fin r), H.Nonempty ∧ ∏ t ∈ H, (x t : ℕ) = (m : ℕ) := by
  have hmap : Hindman.FPFin x m ↔ Hindman.FPFin (coeMulHomPNat ∘ x) (coeMulHomPNat m) := by
    refine ⟨FPFin.map coeMulHomPNat, fun h ↦ ?_⟩
    obtain ⟨s, hs, hfs⟩ := fpFin_exists_of_map_aux coeMulHomPNat h x rfl
    exact (PNat.coe_inj.mp hfs) ▸ hs
  rw [hmap, fpFin_iff_exists_finsetProd]
  rfl

end PNat

end Hindman

/-! ### 2. Multiplicative `IP`, `IP_r`, `IP*`, and `IP_r*` families and dual filter -/

namespace Set

section Semigroup

variable {S : Type*} [Semigroup S]

/-- A subset `A : Set S` of a semigroup is a *multiplicative `IP`-set* if it contains all nonempty
ordered finite products `Hindman.FP x` of some infinite sequence `x : Stream' S`. -/
@[to_additive existing IsIPSet]
def IsMulIPSet (A : Set S) : Prop :=
  ∃ x : Stream' S, ∀ s, Hindman.FP x s → s ∈ A

/-- Definitional equality for `Set.IsMulIPSet`. -/
@[to_additive existing isIPSet_def]
theorem isMulIPSet_def (A : Set S) :
    A.IsMulIPSet = (∃ x : Stream' S, ∀ s, Hindman.FP x s → s ∈ A) := rfl

/-- Unfolding equivalence for `Set.IsMulIPSet`. -/
@[to_additive existing isIPSet_iff, simp, grind =]
theorem isMulIPSet_iff {A : Set S} :
    A.IsMulIPSet ↔ ∃ x : Stream' S, ∀ s, Hindman.FP x s → s ∈ A := Iff.rfl

/-- Supersets of multiplicative `IP`-sets are multiplicative `IP`-sets. -/
@[to_additive existing]
theorem IsMulIPSet.mono {A B : Set S} (hA : A.IsMulIPSet) (hAB : A ⊆ B) : B.IsMulIPSet := by
  obtain ⟨x, hx⟩ := hA
  exact ⟨x, fun s hs ↦ hAB (hx s hs)⟩

/-- On a nonempty semigroup, `Set.univ` is a multiplicative `IP`-set. -/
@[to_additive existing isIPSet_univ]
theorem isMulIPSet_univ [Nonempty S] : (Set.univ : Set S).IsMulIPSet := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  exact ⟨Stream'.const s₀, fun _ _ ↦ Set.mem_univ _⟩

/-- The empty set is never a multiplicative `IP`-set. -/
@[to_additive existing not_isIPSet_empty]
theorem not_isMulIPSet_empty : ¬ (∅ : Set S).IsMulIPSet := by
  rintro ⟨x, hx⟩
  exact hx x.head (Hindman.FP.head x)

/-- The family of multiplicative `IP`-sets in `S` is upward closed. -/
@[to_additive existing isUpward_setOf_isIPSet]
theorem isUpward_setOf_isMulIPSet : SetFamily.IsUpward {A : Set S | A.IsMulIPSet} :=
  fun _ _ hAB hA ↦ hA.mono hAB

/-- On a nonempty semigroup, the family of multiplicative `IP`-sets is proper. -/
@[to_additive existing isProper_setOf_isIPSet]
theorem isProper_setOf_isMulIPSet [Nonempty S] :
    SetFamily.IsProper {A : Set S | A.IsMulIPSet} :=
  ⟨isMulIPSet_univ, not_isMulIPSet_empty⟩

/-- A subset `A : Set S` of a semigroup is a *multiplicative `IP_r`-set* if it contains all
nonempty ordered finite products `Hindman.FPFin x` of some `r`-tuple `x : Fin r → S`. -/
@[to_additive existing IsIPrSet]
def IsMulIPrSet (r : ℕ) (A : Set S) : Prop :=
  ∃ x : Fin r → S, ∀ s, Hindman.FPFin x s → s ∈ A

/-- Definitional equality for `Set.IsMulIPrSet`. -/
@[to_additive existing isIPrSet_def]
theorem isMulIPrSet_def (r : ℕ) (A : Set S) :
    A.IsMulIPrSet r = (∃ x : Fin r → S, ∀ s, Hindman.FPFin x s → s ∈ A) := rfl

/-- Unfolding equivalence for `Set.IsMulIPrSet`. -/
@[to_additive existing isIPrSet_iff, simp, grind =]
theorem isMulIPrSet_iff {r : ℕ} {A : Set S} :
    A.IsMulIPrSet r ↔ ∃ x : Fin r → S, ∀ s, Hindman.FPFin x s → s ∈ A := Iff.rfl

/-- Supersets of multiplicative `IP_r`-sets are multiplicative `IP_r`-sets. -/
@[to_additive existing]
theorem IsMulIPrSet.mono {r : ℕ} {A B : Set S} (hA : A.IsMulIPrSet r) (hAB : A ⊆ B) :
    B.IsMulIPrSet r := by
  obtain ⟨x, hx⟩ := hA
  exact ⟨x, fun s hs ↦ hAB (hx s hs)⟩

/-- Antitonicity in `r`: if `r₁ ≤ r₂`, every multiplicative `IP_{r₂}`-set is a multiplicative
`IP_{r₁}`-set. -/
@[to_additive existing]
theorem IsMulIPrSet.anti_r {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) {A : Set S} (hA : A.IsMulIPrSet r₂) :
    A.IsMulIPrSet r₁ := by
  obtain ⟨x, hx⟩ := hA
  exact ⟨fun i ↦ x (Fin.castLE hle i), fun s hs ↦ hx s (Hindman.FPFin.castLE hle hs)⟩

/-- Every multiplicative `IP`-set is a multiplicative `IP_r`-set for every `r : ℕ`. -/
@[to_additive existing IsIPSet.isIPrSet]
theorem IsMulIPSet.isMulIPrSet {A : Set S} (hA : A.IsMulIPSet) (r : ℕ) : A.IsMulIPrSet r := by
  obtain ⟨x, hx⟩ := hA
  exact ⟨fun i ↦ x.get i, fun s hs ↦ hx s (hs.toFP x)⟩

/-- A subset `A : Set S` is a *multiplicative `IP*`-set* if it intersects every multiplicative
`IP`-set in `S`. -/
@[to_additive existing IsIPStar]
def IsMulIPStar (A : Set S) : Prop :=
  ∀ ⦃B : Set S⦄, B.IsMulIPSet → (A ∩ B).Nonempty

/-- Definitional equality for `Set.IsMulIPStar`. -/
@[to_additive existing isIPStar_def]
theorem isMulIPStar_def (A : Set S) :
    A.IsMulIPStar = (∀ ⦃B : Set S⦄, B.IsMulIPSet → (A ∩ B).Nonempty) := rfl

/-- Unfolding equivalence for `Set.IsMulIPStar`. -/
@[to_additive existing isIPStar_iff, simp, grind =]
theorem isMulIPStar_iff {A : Set S} :
    A.IsMulIPStar ↔ ∀ ⦃B : Set S⦄, B.IsMulIPSet → (A ∩ B).Nonempty := Iff.rfl

/-- Sequence characterization of `Set.IsMulIPStar`: `A` is a multiplicative `IP*`-set if and only
if `A` contains a finite product from every sequence `x : Stream' S`. -/
@[to_additive isIPStar_iff_forall_fs
  /-- Sequence characterization of `Set.IsIPStar`: `A` is an `IP*`-set if and only if `A` contains
  a finite sum from every sequence `x : Stream' S`. -/]
theorem isMulIPStar_iff_forall_fp {A : Set S} :
    A.IsMulIPStar ↔ ∀ x : Stream' S, ∃ s ∈ A, Hindman.FP x s := by
  constructor
  · intro hA x
    obtain ⟨s, hsA, hsFP⟩ := hA (B := {s : S | Hindman.FP x s}) ⟨x, fun _ hs ↦ hs⟩
    exact ⟨s, hsA, hsFP⟩
  · rintro h A' ⟨x, hx⟩
    obtain ⟨s, hsA, hsFP⟩ := h x
    exact ⟨s, hsA, hx s hsFP⟩

/-- Supersets of multiplicative `IP*`-sets are multiplicative `IP*`-sets. -/
@[to_additive existing]
theorem IsMulIPStar.mono {A B : Set S} (hA : A.IsMulIPStar) (hAB : A ⊆ B) : B.IsMulIPStar :=
  fun C hC ↦ (hA hC).mono (Set.inter_subset_inter_left C hAB)

/-- `Set.univ` is a multiplicative `IP*`-set in every semigroup. -/
@[to_additive existing isIPStar_univ]
theorem isMulIPStar_univ : (Set.univ : Set S).IsMulIPStar := by
  rintro B ⟨x, hx⟩
  exact ⟨x.head, Set.mem_univ _, hx x.head (Hindman.FP.head x)⟩

/-- On a nonempty semigroup, the empty set is not a multiplicative `IP*`-set. -/
@[to_additive existing not_isIPStar_empty]
theorem not_isMulIPStar_empty [Nonempty S] : ¬ (∅ : Set S).IsMulIPStar := by
  intro h
  obtain ⟨x, hx, _⟩ := h isMulIPSet_univ
  exact Set.notMem_empty x hx

/-- On a nonempty semigroup, every multiplicative `IP*`-set is nonempty. -/
@[to_additive existing]
theorem IsMulIPStar.nonempty [Nonempty S] {A : Set S} (hA : A.IsMulIPStar) : A.Nonempty := by
  obtain ⟨x, hx, _⟩ := hA isMulIPSet_univ
  exact ⟨x, hx⟩

/-- A subset `A : Set S` is a *multiplicative `IP_r*`-set* if it intersects every multiplicative
`IP_r`-set in `S`. -/
@[to_additive existing IsIPrStar]
def IsMulIPrStar (r : ℕ) (A : Set S) : Prop :=
  ∀ ⦃B : Set S⦄, B.IsMulIPrSet r → (A ∩ B).Nonempty

/-- Definitional equality for `Set.IsMulIPrStar`. -/
@[to_additive existing isIPrStar_def]
theorem isMulIPrStar_def (r : ℕ) (A : Set S) :
    A.IsMulIPrStar r = (∀ ⦃B : Set S⦄, B.IsMulIPrSet r → (A ∩ B).Nonempty) := rfl

/-- Unfolding equivalence for `Set.IsMulIPrStar`. -/
@[to_additive existing isIPrStar_iff, simp, grind =]
theorem isMulIPrStar_iff {r : ℕ} {A : Set S} :
    A.IsMulIPrStar r ↔ ∀ ⦃B : Set S⦄, B.IsMulIPrSet r → (A ∩ B).Nonempty := Iff.rfl

/-- Supersets of multiplicative `IP_r*`-sets are multiplicative `IP_r*`-sets. -/
@[to_additive existing]
theorem IsMulIPrStar.mono {r : ℕ} {A B : Set S} (hA : A.IsMulIPrStar r) (hAB : A ⊆ B) :
    B.IsMulIPrStar r :=
  fun C hC ↦ (hA hC).mono (Set.inter_subset_inter_left C hAB)

/-- Monotonicity in `r`: if `r₁ ≤ r₂`, every multiplicative `IP_{r₁}*`-set is a multiplicative
`IP_{r₂}*`-set. -/
@[to_additive existing]
theorem IsMulIPrStar.mono_r {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) {A : Set S} (hA : A.IsMulIPrStar r₁) :
    A.IsMulIPrStar r₂ :=
  fun _ hB ↦ hA (hB.anti_r hle)

/-- Every multiplicative `IP_r*`-set is a multiplicative `IP*`-set. -/
@[to_additive existing IsIPrStar.isIPStar]
theorem IsMulIPrStar.isMulIPStar {r : ℕ} {A : Set S} (h : A.IsMulIPrStar r) : A.IsMulIPStar :=
  fun _ hB ↦ h (hB.isMulIPrSet r)

/-- No subset is a multiplicative `IP_0*`-set since `∅` is vacuously a multiplicative `IP_0`-set. -/
@[to_additive existing not_isIPrStar_zero]
theorem not_isMulIPrStar_zero (A : Set S) : ¬ A.IsMulIPrStar 0 := by
  intro h
  have hempty : (∅ : Set S).IsMulIPrSet 0 :=
    ⟨Fin.elim0, fun s hs ↦ False.elim (Hindman.not_fpFin_zero Fin.elim0 s hs)⟩
  obtain ⟨x, _, hx⟩ := h hempty
  exact Set.notMem_empty x hx

/-- **Multiplicative Hindman partition regularity**: `{A : Set S | A.IsMulIPSet}` has the Ramsey
property. -/
@[to_additive existing hasRamseyProperty_setOf_isIPSet]
theorem hasRamseyProperty_setOf_isMulIPSet :
    SetFamily.HasRamseyProperty {A : Set S | A.IsMulIPSet} := by
  rintro A B ⟨x, hx⟩
  have hfin : ({A, B} : Set (Set S)).Finite := (Set.finite_singleton B).insert A
  have hcov : ∀ s, Hindman.FP x s → s ∈ ⋃₀ ({A, B} : Set (Set S)) := by
    intro s hs
    simpa only [Set.sUnion_insert, Set.sUnion_singleton] using hx s hs
  obtain ⟨c, hc, b, hb⟩ := Hindman.FP_partition_regular x {A, B} hfin hcov
  rcases Set.mem_insert_iff.mp hc with rfl | hcB
  · exact Or.inl ⟨b, hb⟩
  · rw [Set.mem_singleton_iff] at hcB
    subst hcB
    exact Or.inr ⟨b, hb⟩

/-- Binary intersection closure of multiplicative `IP*`-sets. -/
@[to_additive existing]
theorem IsMulIPStar.inter {A B : Set S} (hA : A.IsMulIPStar) (hB : B.IsMulIPStar) :
    (A ∩ B).IsMulIPStar :=
  (SetFamily.isFilter_dual_iff_hasRamseyProperty isUpward_setOf_isMulIPSet).mpr
    hasRamseyProperty_setOf_isMulIPSet hA hB

/-- Finite indexed intersection closure of multiplicative `IP*`-sets anchored at `A₀`. -/
@[to_additive existing]
theorem IsMulIPStar.biInter_finset {ι : Type*} {I : Finset ι} {F : ι → Set S} {A₀ : Set S}
    (hA₀ : A₀.IsMulIPStar) (hF : ∀ i ∈ I, (F i).IsMulIPStar) :
    (A₀ ∩ ⋂ i ∈ I, F i).IsMulIPStar := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using hA₀
  | @insert a s ha ih =>
    have hrec : (A₀ ∩ ⋂ i ∈ s, F i).IsMulIPStar :=
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    have hfa : (F a).IsMulIPStar := hF a (Finset.mem_insert_self a s)
    have heq : A₀ ∩ ⋂ i ∈ insert a s, F i = F a ∩ (A₀ ∩ ⋂ i ∈ s, F i) := by
      rw [Finset.set_biInter_insert]
      ext x
      simp only [Set.mem_inter_iff]
      tauto
    rw [heq]
    exact hfa.inter hrec

end Semigroup

/-- The canonical proper filter on a nonempty semigroup `S` whose members are the multiplicative
`IP*`-sets. -/
@[to_additive existing ipStarFilter]
def mulIPStarFilter (S : Type*) [Semigroup S] [Nonempty S] : Filter S :=
  SetFamily.dualFilter {B : Set S | B.IsMulIPSet} isUpward_setOf_isMulIPSet
    isProper_setOf_isMulIPSet hasRamseyProperty_setOf_isMulIPSet

/-- Membership characterization for `Set.mulIPStarFilter`. -/
@[to_additive existing mem_ipStarFilter_iff, simp, grind =]
theorem mem_mulIPStarFilter_iff {S : Type*} [Semigroup S] [Nonempty S] {A : Set S} :
    A ∈ mulIPStarFilter S ↔ A.IsMulIPStar := Iff.rfl

/-- `Set.mulIPStarFilter S` is a proper (`NeBot`) filter on every nonempty semigroup `S`. -/
@[to_additive existing ipStarFilter_neBot]
theorem mulIPStarFilter_neBot (S : Type*) [Semigroup S] [Nonempty S] :
    (mulIPStarFilter S).NeBot :=
  SetFamily.neBot_dualFilter isUpward_setOf_isMulIPSet isProper_setOf_isMulIPSet
    hasRamseyProperty_setOf_isMulIPSet

/-! ### 3. Injective-sequence multiplicative `IP` and `IP*` families on `ℕ+` -/

section InjMulPNat

/-- A subset `A : Set ℕ+` is an *injective-sequence multiplicative `IP`-set* if it contains all
nonempty finite products `Hindman.FP x` of some injective sequence `x : Stream' ℕ+`. -/
def IsInjMulIPSet (A : Set ℕ+) : Prop :=
  ∃ x : Stream' ℕ+, Function.Injective x ∧ ∀ s, Hindman.FP x s → s ∈ A

/-- Definitional equality for `Set.IsInjMulIPSet`. -/
theorem isInjMulIPSet_def (A : Set ℕ+) :
    A.IsInjMulIPSet = (∃ x : Stream' ℕ+, Function.Injective x ∧ ∀ s, Hindman.FP x s → s ∈ A) :=
  rfl

/-- Unfolding equivalence for `Set.IsInjMulIPSet`. -/
@[simp, grind =] theorem isInjMulIPSet_iff {A : Set ℕ+} :
    A.IsInjMulIPSet ↔ ∃ x : Stream' ℕ+, Function.Injective x ∧ ∀ s, Hindman.FP x s → s ∈ A :=
  Iff.rfl

/-- Supersets of injective-sequence multiplicative `IP`-sets are injective-sequence multiplicative
`IP`-sets. -/
theorem IsInjMulIPSet.mono {A B : Set ℕ+} (hA : A.IsInjMulIPSet) (hAB : A ⊆ B) :
    B.IsInjMulIPSet := by
  obtain ⟨x, hinj, hx⟩ := hA
  exact ⟨x, hinj, fun s hs ↦ hAB (hx s hs)⟩

/-- Every injective-sequence multiplicative `IP`-set in `ℕ+` is a multiplicative `IP`-set. -/
theorem IsInjMulIPSet.isMulIPSet {A : Set ℕ+} (hA : A.IsInjMulIPSet) : A.IsMulIPSet := by
  obtain ⟨x, _, hx⟩ := hA
  exact ⟨x, hx⟩

/-- A subset `A : Set ℕ+` is an *injective-sequence multiplicative `IP*`-set* if it intersects
every injective-sequence multiplicative `IP`-set in `ℕ+`. -/
def IsInjMulIPStar (A : Set ℕ+) : Prop :=
  ∀ ⦃B : Set ℕ+⦄, B.IsInjMulIPSet → (A ∩ B).Nonempty

/-- Definitional equality for `Set.IsInjMulIPStar`. -/
theorem isInjMulIPStar_def (A : Set ℕ+) :
    A.IsInjMulIPStar = (∀ ⦃B : Set ℕ+⦄, B.IsInjMulIPSet → (A ∩ B).Nonempty) := rfl

/-- Unfolding equivalence for `Set.IsInjMulIPStar`. -/
@[simp, grind =] theorem isInjMulIPStar_iff {A : Set ℕ+} :
    A.IsInjMulIPStar ↔ ∀ ⦃B : Set ℕ+⦄, B.IsInjMulIPSet → (A ∩ B).Nonempty := Iff.rfl

/-- Sequence characterization of `Set.IsInjMulIPStar`: `A` meets `FP x` for every injective
sequence `x : Stream' ℕ+`. -/
theorem isInjMulIPStar_iff_forall_inj_fp {A : Set ℕ+} :
    A.IsInjMulIPStar ↔ ∀ x : Stream' ℕ+, Function.Injective x → ∃ s ∈ A, Hindman.FP x s := by
  constructor
  · intro hA x hinj
    obtain ⟨s, hsA, hsFP⟩ := hA (B := {s : ℕ+ | Hindman.FP x s}) ⟨x, hinj, fun _ hs ↦ hs⟩
    exact ⟨s, hsA, hsFP⟩
  · rintro h B ⟨x, hinj, hx⟩
    obtain ⟨s, hsA, hsFP⟩ := h x hinj
    exact ⟨s, hsA, hx s hsFP⟩

/-- Supersets of injective-sequence multiplicative `IP*`-sets are injective-sequence multiplicative
`IP*`-sets. -/
theorem IsInjMulIPStar.mono {A B : Set ℕ+} (hA : A.IsInjMulIPStar) (hAB : A ⊆ B) :
    B.IsInjMulIPStar :=
  fun C hC ↦ (hA hC).mono (Set.inter_subset_inter_left C hAB)

/-- `Set.univ : Set ℕ+` is an injective-sequence multiplicative `IP*`-set. -/
theorem isInjMulIPStar_univ : (Set.univ : Set ℕ+).IsInjMulIPStar := by
  rintro B ⟨x, _, hx⟩
  exact ⟨x.head, Set.mem_univ _, hx x.head (Hindman.FP.head x)⟩

/-- Every unrestricted multiplicative `IP*`-set in `ℕ+` is an injective-sequence multiplicative
`IP*`-set. -/
theorem IsMulIPStar.isInjMulIPStar {A : Set ℕ+} (hA : A.IsMulIPStar) : A.IsInjMulIPStar :=
  fun _ hB ↦ hA hB.isMulIPSet

private lemma exists_gt_index_gt_val_of_injective {x : Stream' ℕ+} (hinj : Function.Injective x)
    (I M : ℕ) : ∃ j : ℕ, I < j ∧ M < (x.get j : ℕ) := by
  have hfin_val : ({n : ℕ+ | (n : ℕ) ≤ M}).Finite :=
    ((Set.finite_le_nat M).preimage PNat.coe_injective.injOn)
  have hfin_pre : ({j : ℕ | (x.get j : ℕ) ≤ M}).Finite :=
    hfin_val.preimage hinj.injOn
  have hfin_bad : ({j : ℕ | j ≤ I} ∪ {j : ℕ | (x.get j : ℕ) ≤ M}).Finite :=
    (Set.finite_le_nat I).union hfin_pre
  obtain ⟨j, hj⟩ := hfin_bad.infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hj
  exact ⟨j, hj.1, hj.2⟩

/-- `A : Set ℕ+` is an injective-sequence multiplicative `IP`-set if and only if there exists a
strictly increasing sequence `x : Stream' ℕ+` with `2 ≤ x.get n` for all `n` and
`∀ s, Hindman.FP x s → s ∈ A`. -/
theorem isInjMulIPSet_iff_exists_strictMono {A : Set ℕ+} :
    A.IsInjMulIPSet ↔
      ∃ x : Stream' ℕ+, StrictMono x ∧ (∀ n : ℕ, (2 : ℕ+) ≤ x.get n) ∧
        ∀ s, Hindman.FP x s → s ∈ A := by
  constructor
  · rintro ⟨x, hinj, hx⟩
    have hex0 : ∃ j : ℕ, 1 < (x.get j : ℕ) := by
      obtain ⟨j, _, hj⟩ := exists_gt_index_gt_val_of_injective hinj 0 1
      exact ⟨j, hj⟩
    let step : ℕ → ℕ :=
      Nat.rec (Classical.choose hex0) fun _ prev ↦
        Classical.choose (exists_gt_index_gt_val_of_injective hinj prev (x.get prev : ℕ))
    have hstep_idx : StrictMono step := strictMono_nat_of_lt_succ fun k ↦
      (Classical.choose_spec
        (exists_gt_index_gt_val_of_injective hinj (step k) (x.get (step k) : ℕ))).1
    let y : Stream' ℕ+ := fun k ↦ x.get (step k)
    have hy_strict : StrictMono y := strictMono_nat_of_lt_succ fun k ↦
      (Classical.choose_spec
        (exists_gt_index_gt_val_of_injective hinj (step k) (x.get (step k) : ℕ))).2
    have hy_ge2 : ∀ k : ℕ, (2 : ℕ+) ≤ y.get k := by
      intro k
      have h0 : (2 : ℕ+) ≤ y.get 0 := by
        change 2 ≤ (x.get (Classical.choose hex0) : ℕ)
        exact Classical.choose_spec hex0
      exact h0.trans (hy_strict.monotone (Nat.zero_le k))
    refine ⟨y, hy_strict, hy_ge2, fun s hs ↦ hx s ?_⟩
    obtain ⟨H, hH, hprod⟩ := Hindman.fp_pnat_iff_exists_finsetProd.mp hs
    refine Hindman.fp_pnat_iff_exists_finsetProd.mpr
      ⟨H.map ⟨step, hstep_idx.injective⟩, hH.map, ?_⟩
    rw [Finset.prod_map]
    exact hprod
  · rintro ⟨x, hstrict, _, hx⟩
    exact ⟨x, hstrict.injective, hx⟩

end InjMulPNat

end Set
