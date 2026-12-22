module

public import PaperLib.Combinatorics.Polytope.PolygonTriangulation.Triangle

/-!
# Structural Decompositions and Extremal Witnesses for Polygon Triangulations

Binary and ternary sub-polygon decompositions of convex `n`-gon triangulations along boundary-edge
quadruples, together with explicit extremal and illustrative triangulation witnesses.

## Main definitions

- `PaperLib.PolygonTriangulation.inscribedHalfGon`:
  explicit triangulation of the convex `n`-gon (`4 ≤ n`) realizing `n / 2 - 2` internal
  triangles.

## Main results

- `PaperLib.PolygonTriangulation.exists_noInternal_binary_decomp`:
  binary decomposition of any triangulation of a convex `n`-gon (`5 ≤ n`) having no internal
  triangles into two strictly smaller triangulations with no internal triangles, preserving
  incident boundary-edge quadruples.
- `PaperLib.PolygonTriangulation.exists_internal_ternary_decomp`:
  ternary decomposition of any triangulation having at least one internal triangle into three
  strictly smaller triangulations around the three diagonal sides of an internal triangle,
  splitting the internal triangle count additively (`I(T) = I(T_X) + I(T_Y) + I(T_Z) + 1`).
- `PaperLib.PolygonTriangulation.internalTriangleCount_inscribedHalfGon`:
  verification that `inscribedHalfGon n hn` achieves `n / 2 - 2` internal triangles.

## References

- T. Koshy, *Catalan Numbers with Applications*, Oxford University Press (2008),
  DOI `10.1093/acprof:oso/9780195334548.001.0001`.
- F. Hurtado and M. Noy, *Graph of triangulations of a convex polygon and tree of triangulations*,
  Computational Geometry **13** (1999), 179–188, DOI `10.1016/s0925-7721(99)00016-4`.
- D. D. Sleator, R. E. Tarjan, and W. P. Thurston, *Rotation distance, triangulations, and
  hyperbolic geometry*, Journal of the American Mathematical Society **1** (1988), 647–681,
  DOI `10.1090/s0894-0347-1988-0928904-4`.
* Rob Silversmith, *Cross-ratio degrees and triangulations*, arXiv:2310.07377 (2023) (source
  licensed under CC BY 4.0).
-/

namespace PaperLib

public section

namespace PolygonTriangulation

/-! ### Cyclic Rotation Helpers and Pulled-Back Left Cap Triangulations -/

private lemma edgeRotate_val_eq_mod {n : ℕ} (e : Fin n) :
    (PolygonDiagonal.edgeRotate e).val = (e.val + 1) % n := by
  have he := e.isLt; rw [PolygonDiagonal.edgeRotate_val]
  split_ifs with h
  · exact (Nat.mod_eq_of_lt h).symm
  · have h1 : e.val + 1 = n := by omega
    rw [h1, Nat.mod_self]

private lemma edgeRotate_iterate_val {n : ℕ} (r : ℕ) (e : Fin n) :
    (PolygonDiagonal.edgeRotate^[r] e).val = (e.val + r) % n := by
  induction r with
  | zero => simp [Nat.mod_eq_of_lt e.isLt]
  | succ r ih =>
    rw [Function.iterate_succ_apply', edgeRotate_val_eq_mod, ih, Nat.mod_add_mod, add_assoc]

private lemma edgeRotateEquiv_pow_apply {n : ℕ} (r : ℕ) (e : Fin n) :
    ((PolygonDiagonal.edgeRotateEquiv n ^ r : Equiv.Perm (Fin n)) e) =
      PolygonDiagonal.edgeRotate^[r] e := by
  induction r generalizing e with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, Function.iterate_succ_apply, ih,
      PolygonDiagonal.edgeRotateEquiv_apply]

private lemma add_sub_mod_eq {n a x : ℕ} (ha : a < n) (hx : x < n) :
    (x + (n - a)) % n = if a ≤ x then x - a else x + (n - a) := by
  split_ifs with h
  · rw [show x + (n - a) = (x - a) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma card_filter_Ico {n : ℕ} (u v : ℕ) (huv : u ≤ v) (hvn : v ≤ n) :
    (Finset.univ.filter fun e : Fin n ↦ u ≤ e.val ∧ e.val < v).card = v - u := by
  let fn : Fin (v - u) → Fin n := fun j ↦ ⟨j.val + u, by have := j.isLt; omega⟩
  have hinj : Function.Injective fn := fun j₁ j₂ h ↦
    Fin.ext (by have hv := congrArg Fin.val h; dsimp only [fn] at hv; omega)
  have hmap : (Finset.univ.filter fun e : Fin n ↦ u ≤ e.val ∧ e.val < v) =
      Finset.univ.image fn := by
    ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨fun ⟨_, _⟩ ↦ ⟨⟨e.val - u, by omega⟩, Fin.ext (by dsimp only [fn]; omega)⟩,
      fun ⟨j, hj⟩ ↦ ?_⟩
    rw [← hj]; have := j.isLt; dsimp only [fn]; omega
  rw [hmap, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

private lemma rotate_iterate_quadruples {n : ℕ} (r : ℕ) (T : PolygonTriangulation n) :
    (rotate^[r] T).diagonalQuadruples =
      T.diagonalQuadruples.image (Finset.image (PolygonDiagonal.edgeRotate^[r])) := by
  induction r with
  | zero => ext S; simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', diagonalQuadruples_rotate, ih, Finset.image_image]
    refine Finset.image_congr fun A _ ↦ ?_
    simp only [Function.comp_apply, Finset.image_image]
    exact Finset.image_congr fun x _ ↦
      (Function.iterate_succ_apply' PolygonDiagonal.edgeRotate r x).symm

private lemma diag_rot_vals {n : ℕ} (d : PolygonDiagonal n) :
    d.rotate.lo.val = (if d.hi.val + 1 < n then d.lo.val + 1 else 0) ∧
    d.rotate.hi.val = (if d.hi.val + 1 < n then d.hi.val + 1 else d.lo.val + 1) := by
  constructor
  · change (if h : d.hi.val + 1 < n then (⟨⟨d.lo.val + 1, _⟩, ⟨d.hi.val + 1, h⟩, _, _⟩ :
      PolygonDiagonal n) else ⟨⟨0, _⟩, ⟨d.lo.val + 1, _⟩, _, _⟩).lo.val = _
    split_ifs <;> rfl
  · change (if h : d.hi.val + 1 < n then (⟨⟨d.lo.val + 1, _⟩, ⟨d.hi.val + 1, h⟩, _, _⟩ :
      PolygonDiagonal n) else ⟨⟨0, _⟩, ⟨d.lo.val + 1, _⟩, _, _⟩).hi.val = _
    split_ifs <;> rfl

private lemma rotate_diag_endpoints {n : ℕ} (d : PolygonDiagonal n) :
    ({d.rotate.lo, d.rotate.hi} : Finset (Fin n)) =
      {PolygonDiagonal.edgeRotate d.lo, PolygonDiagonal.edgeRotate d.hi} := by
  have hd1 := d.lo_add_one_lt_hi; have := d.hi.isLt
  have ⟨hlo, hhi⟩ := diag_rot_vals d; have h1 : d.lo.val + 1 < n := by omega
  by_cases h : d.hi.val + 1 < n
  · simp only [h, ite_true] at hlo hhi
    rw [show d.rotate.lo = PolygonDiagonal.edgeRotate d.lo from
        Fin.ext (by simp only [hlo, PolygonDiagonal.edgeRotate_val, h1, ite_true]),
      show d.rotate.hi = PolygonDiagonal.edgeRotate d.hi from
        Fin.ext (by simp only [hhi, PolygonDiagonal.edgeRotate_val, h, ite_true])]
  · simp only [h, ite_false] at hlo hhi
    rw [show d.rotate.lo = PolygonDiagonal.edgeRotate d.hi from
        Fin.ext (by simp only [hlo, PolygonDiagonal.edgeRotate_val, h, ite_false]),
      show d.rotate.hi = PolygonDiagonal.edgeRotate d.lo from
        Fin.ext (by simp only [hhi, PolygonDiagonal.edgeRotate_val, h1, ite_true]),
      Finset.pair_comm]

private lemma rotate_iterate_diag_endpoints {n : ℕ} (r : ℕ) (d : PolygonDiagonal n) :
    ({(PolygonDiagonal.rotate^[r] d).lo, (PolygonDiagonal.rotate^[r] d).hi} : Finset (Fin n)) =
      {PolygonDiagonal.edgeRotate^[r] d.lo, PolygonDiagonal.edgeRotate^[r] d.hi} := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', rotate_diag_endpoints]
    simpa only [Finset.image_insert, Finset.image_singleton, Function.iterate_succ_apply'] using
      congrArg (Finset.image PolygonDiagonal.edgeRotate) ih

private lemma mem_diagonals_rotate_iterate_iff {n : ℕ} (r : ℕ) (T : PolygonTriangulation n)
    (d : PolygonDiagonal n) :
    PolygonDiagonal.rotate^[r] d ∈ (rotate^[r] T).diagonals ↔ d ∈ T.diagonals := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', rotate_mem_rotate_iff, ih]

private lemma eq_of_pair_val_eq {n : ℕ} {d₁ d₂ : PolygonDiagonal n}
    (h : ({d₁.lo.val, d₁.hi.val} : Finset ℕ) = {d₂.lo.val, d₂.hi.val}) : d₁ = d₂ := by
  have h1 := d₁.lo_add_one_lt_hi; have h2 := d₂.lo_add_one_lt_hi
  have hm : ∀ x, (x = d₁.lo.val ∨ x = d₁.hi.val) ↔ (x = d₂.lo.val ∨ x = d₂.hi.val) :=
    fun x ↦ by simpa using Finset.ext_iff.mp h x
  have := (hm d₁.lo.val).mp (Or.inl rfl); have := (hm d₁.hi.val).mp (Or.inr rfl)
  have := (hm d₂.lo.val).mpr (Or.inl rfl); have := (hm d₂.hi.val).mpr (Or.inr rfl)
  ext <;> omega

private lemma mem_rotate_iterate_of_endpoints {n : ℕ} {r : ℕ}
    {T : PolygonTriangulation n} {d d' : PolygonDiagonal n} (hd : d ∈ T.diagonals)
    (hp : ({d'.lo.val, d'.hi.val} : Finset ℕ) =
      {(d.lo.val + r) % n, (d.hi.val + r) % n}) :
    d' ∈ (rotate^[r] T).diagonals := by
  have he := congrArg (Finset.image Fin.val) (rotate_iterate_diag_endpoints r d)
  simp only [Finset.image_insert, Finset.image_singleton, edgeRotate_iterate_val] at he
  rw [← eq_of_pair_val_eq (he.trans hp.symm)]
  exact (mem_diagonals_rotate_iterate_iff r T d).mpr hd

private lemma rotate_tri_vertices {n : ℕ} (Δ : PolygonTriangle n) :
    ({Δ.rotate.v0, Δ.rotate.v1, Δ.rotate.v2} : Finset (Fin n)) =
      {PolygonDiagonal.edgeRotate Δ.v0, PolygonDiagonal.edgeRotate Δ.v1,
        PolygonDiagonal.edgeRotate Δ.v2} := by
  have h01 : Δ.v0.val < Δ.v1.val := Δ.v0_lt_v1; have h12 : Δ.v1.val < Δ.v2.val := Δ.v1_lt_v2
  have := Δ.v2.isLt; have ⟨r0, r1, r2⟩ := PolygonTriangle.rotate_vals Δ
  have h0 : Δ.v0.val + 1 < n := by omega
  have h1 : Δ.v1.val + 1 < n := by omega
  by_cases h : Δ.v2.val + 1 < n
  · simp only [h, ite_true] at r0 r1 r2
    rw [show Δ.rotate.v0 = PolygonDiagonal.edgeRotate Δ.v0 from
        Fin.ext (by simp only [r0, PolygonDiagonal.edgeRotate_val, h0, ite_true]),
      show Δ.rotate.v1 = PolygonDiagonal.edgeRotate Δ.v1 from
        Fin.ext (by simp only [r1, PolygonDiagonal.edgeRotate_val, h1, ite_true]),
      show Δ.rotate.v2 = PolygonDiagonal.edgeRotate Δ.v2 from
        Fin.ext (by simp only [r2, PolygonDiagonal.edgeRotate_val, h, ite_true])]
  · simp only [h, ite_false] at r0 r1 r2
    rw [show Δ.rotate.v0 = PolygonDiagonal.edgeRotate Δ.v2 from
        Fin.ext (by simp only [r0, PolygonDiagonal.edgeRotate_val, h, ite_false]),
      show Δ.rotate.v1 = PolygonDiagonal.edgeRotate Δ.v0 from
        Fin.ext (by simp only [r1, PolygonDiagonal.edgeRotate_val, h0, ite_true]),
      show Δ.rotate.v2 = PolygonDiagonal.edgeRotate Δ.v1 from
        Fin.ext (by simp only [r2, PolygonDiagonal.edgeRotate_val, h1, ite_true])]
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma rotate_iterate_tri_vertices {n : ℕ} (r : ℕ) (Δ : PolygonTriangle n) :
    ({(PolygonTriangle.rotate^[r] Δ).v0, (PolygonTriangle.rotate^[r] Δ).v1,
      (PolygonTriangle.rotate^[r] Δ).v2} : Finset (Fin n)) =
      {PolygonDiagonal.edgeRotate^[r] Δ.v0, PolygonDiagonal.edgeRotate^[r] Δ.v1,
        PolygonDiagonal.edgeRotate^[r] Δ.v2} := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', rotate_tri_vertices]
    have h := congrArg (Finset.image PolygonDiagonal.edgeRotate) ih
    simpa only [Finset.image_insert, Finset.image_singleton,
      Function.iterate_succ_apply'] using h

private lemma mem_internalTriangles_rotate_iterate_iff {n : ℕ} (r : ℕ)
    (T : PolygonTriangulation n) (Δ : PolygonTriangle n) :
    PolygonTriangle.rotate^[r] Δ ∈ (rotate^[r] T).internalTriangles ↔
      Δ ∈ T.internalTriangles := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', mem_internalTriangles_iff,
      mem_triangles_iff, PolygonTriangle.mem_rotate_iff, PolygonTriangle.isInternal_rotate_iff,
      ← mem_triangles_iff, ← mem_internalTriangles_iff, ih]

private lemma rotate_iterate_v2_le_iff {n : ℕ} (r k : ℕ) (Δ : PolygonTriangle n) :
    (PolygonTriangle.rotate^[r] Δ).v2.val ≤ k ↔
      (Δ.v0.val + r) % n ≤ k ∧ (Δ.v1.val + r) % n ≤ k ∧ (Δ.v2.val + r) % n ≤ k := by
  set Γ := PolygonTriangle.rotate^[r] Δ
  have h01 : Γ.v0.val < Γ.v1.val := Γ.v0_lt_v1; have h12 : Γ.v1.val < Γ.v2.val := Γ.v1_lt_v2
  have hv : ({Γ.v0.val, Γ.v1.val, Γ.v2.val} : Finset ℕ) =
      {(Δ.v0.val + r) % n, (Δ.v1.val + r) % n, (Δ.v2.val + r) % n} := by
    have he := congrArg (Finset.image Fin.val) (rotate_iterate_tri_vertices r Δ)
    simpa only [Finset.image_insert, Finset.image_singleton, edgeRotate_iterate_val] using he
  have hfa : (∀ x ∈ ({Γ.v0.val, Γ.v1.val, Γ.v2.val} : Finset ℕ), x ≤ k) ↔
      (∀ x ∈ ({(Δ.v0.val + r) % n, (Δ.v1.val + r) % n, (Δ.v2.val + r) % n} : Finset ℕ),
        x ≤ k) := by rw [hv]
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hfa
  omega

private lemma card_filter_rotate_iterate_internalTriangles {n : ℕ}
    (T : PolygonTriangulation n) (r k : ℕ) :
    ((rotate^[r] T).internalTriangles.filter fun Γ ↦ Γ.v2.val ≤ k).card =
      (T.internalTriangles.filter fun Δ ↦
        (Δ.v0.val + r) % n ≤ k ∧ (Δ.v1.val + r) % n ≤ k ∧ (Δ.v2.val + r) % n ≤ k).card := by
  have hrot_eq : (PolygonTriangle.rotateEquiv n : PolygonTriangle n → _) =
      PolygonTriangle.rotate := funext PolygonTriangle.rotateEquiv_apply
  have hinj : Function.Injective (PolygonTriangle.rotate^[r] : PolygonTriangle n → _) := by
    rw [← hrot_eq]; exact (PolygonTriangle.rotateEquiv n).injective.iterate r
  have himg : (rotate^[r] T).internalTriangles.filter (fun Γ ↦ Γ.v2.val ≤ k) =
      (T.internalTriangles.filter fun Δ ↦
        (Δ.v0.val + r) % n ≤ k ∧ (Δ.v1.val + r) % n ≤ k ∧ (Δ.v2.val + r) % n ≤ k).image
        (PolygonTriangle.rotate^[r]) := by
    ext Γ; simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hΓ, hle⟩
      obtain ⟨Δ, hΔeq⟩ := ((PolygonTriangle.rotateEquiv n).surjective.iterate r) Γ
      rw [hrot_eq] at hΔeq; subst hΔeq
      exact ⟨Δ, ⟨(mem_internalTriangles_rotate_iterate_iff r T Δ).mp hΓ,
        (rotate_iterate_v2_le_iff r k Δ).mp hle⟩, rfl⟩
    · rintro ⟨Δ, ⟨hΔ, hle⟩, rfl⟩
      exact ⟨(mem_internalTriangles_rotate_iterate_iff r T Δ).mpr hΔ,
        (rotate_iterate_v2_le_iff r k Δ).mpr hle⟩
  rw [himg, Finset.card_image_of_injective _ hinj]

private def leftCapTriangulation {n : ℕ} (T : PolygonTriangulation n) {k : ℕ} (hk : 2 ≤ k)
    (hkn : k + 2 ≤ n)
    (hd : (⟨⟨0, by omega⟩, ⟨k, by omega⟩, by dsimp only; omega, by dsimp only; omega⟩ :
      PolygonDiagonal n) ∈ T.diagonals) : PolygonTriangulation (k + 2) :=
  let d : PolygonDiagonal n :=
    ⟨⟨0, by omega⟩, ⟨k, by omega⟩, by dsimp only; omega, by dsimp only; omega⟩
  let d₀ : PolygonDiagonal (k + 2) :=
    ⟨⟨0, by omega⟩, ⟨k, by omega⟩, by dsimp only; omega, by dsimp only; omega⟩
  have hdk : d.hi.val - d.lo.val + 1 = k + 1 := rfl
  let liftLFun : PolygonDiagonal (d.hi.val - d.lo.val + 1) → PolygonDiagonal (k + 2) := fun e ↦
    ⟨⟨e.lo.val, by have := e.lo_add_one_lt_hi
                   have := Nat.lt_of_lt_of_eq e.hi.isLt hdk; omega⟩,
     ⟨e.hi.val, by have he := Nat.lt_of_lt_of_eq e.hi.isLt hdk; omega⟩,
     e.lo_add_one_lt_hi, by have he := Nat.lt_of_lt_of_eq e.hi.isLt hdk; dsimp only; omega⟩
  have hlift_inj : Function.Injective liftLFun := fun e₁ e₂ h ↦ by
    have h1 := congrArg (·.lo.val) h; have h2 := congrArg (·.hi.val) h
    ext <;> [exact h1; exact h2]
  let T₁ := (splitDiagonalEquiv d ⟨T, hd⟩).1
  let S := insert d₀ (T₁.diagonals.image liftLFun)
  have hd0_not : d₀ ∉ T₁.diagonals.image liftLFun := by
    simp only [Finset.mem_image, not_exists, not_and]; intro e _ h
    have hlo := congrArg (·.lo.val) h; have hhi := congrArg (·.hi.val) h
    have hnw := e.not_wrap; change ¬ (e.lo.val = 0 ∧ e.hi.val + 1 = k + 1) at hnw
    dsimp only [d₀, liftLFun] at hlo hhi; omega
  have hcl : (polygonDiagonalGraph (k + 2)).IsClique (S : Set _) := by
    intro x hx y hy hxy; simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_image] at hx hy
    refine ⟨hxy, ?_⟩
    rcases hx with rfl | ⟨e₁, he₁, rfl⟩ <;> rcases hy with rfl | ⟨e₂, he₂, rfl⟩
    · exact PolygonDiagonal.not_crosses_self _
    · have he := Nat.lt_of_lt_of_eq e₂.hi.isLt hdk
      rw [PolygonDiagonal.crosses_iff]; dsimp only [d₀, liftLFun] at *; omega
    · have he := Nat.lt_of_lt_of_eq e₁.hi.isLt hdk
      rw [PolygonDiagonal.crosses_iff]; dsimp only [d₀, liftLFun] at *; omega
    · have hnc := T₁.not_crosses_of_mem he₁ he₂
      rw [PolygonDiagonal.crosses_iff] at hnc ⊢; exact hnc
  ⟨S, hcl, by
    rw [Finset.card_insert_of_notMem hd0_not, Finset.card_image_of_injective _ hlift_inj,
      T₁.card_diagonals, hdk]; omega⟩

private lemma mem_leftCapTriangulation_iff {n : ℕ} (T : PolygonTriangulation n) {k : ℕ}
    (hk : 2 ≤ k) (hkn : k + 2 ≤ n)
    (hd : (⟨⟨0, by omega⟩, ⟨k, by omega⟩, by dsimp only; omega, by dsimp only; omega⟩ :
      PolygonDiagonal n) ∈ T.diagonals)
    (e : PolygonDiagonal (k + 2)) :
    e ∈ (leftCapTriangulation T hk hkn hd).diagonals ↔
      ∃ (_ : e.hi.val ≤ k),
        (⟨⟨e.lo.val, by have := e.lo.isLt; omega⟩, ⟨e.hi.val, by have := e.hi.isLt; omega⟩,
          e.lo_add_one_lt_hi, by dsimp only; omega⟩ : PolygonDiagonal n) ∈ T.diagonals := by
  let d : PolygonDiagonal n :=
    ⟨⟨0, by omega⟩, ⟨k, by omega⟩, by dsimp only; omega, by dsimp only; omega⟩
  let d₀ : PolygonDiagonal (k + 2) :=
    ⟨⟨0, by omega⟩, ⟨k, by omega⟩, by dsimp only; omega, by dsimp only; omega⟩
  have hdk : d.hi.val - d.lo.val + 1 = k + 1 := rfl
  change e ∈ insert d₀ ((splitDiagonalEquiv d ⟨T, hd⟩).1.diagonals.image _) ↔ _
  simp only [Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro (rfl | ⟨e₁, he₁, rfl⟩)
    · exact ⟨by dsimp [d₀]; omega, hd⟩
    · have he := Nat.lt_of_lt_of_eq e₁.hi.isLt hdk
      refine ⟨by dsimp only; omega, ?_⟩
      have hm := (mem_splitDiagonalEquiv_fst_iff hd).mp he₁
      convert hm using 1
      ext <;> simp [PolygonDiagonal.liftInner_lo, PolygonDiagonal.liftInner_hi, d]
  · rintro ⟨hhi, hmem⟩
    by_cases hed : e = d₀
    · exact Or.inl hed
    · right
      have he_ne_d : (⟨⟨e.lo.val, by have := e.lo.isLt; omega⟩,
          ⟨e.hi.val, by have := e.hi.isLt; omega⟩, e.lo_add_one_lt_hi,
          by dsimp only; omega⟩ : PolygonDiagonal n) ≠ d := fun h ↦ hed (by
        have h1 := congrArg (·.lo.val) h; have h2 := congrArg (·.hi.val) h
        ext <;> dsimp [d, d₀] at h1 h2 ⊢ <;> omega)
      obtain ⟨e₁, he₁⟩ := PolygonDiagonal.exists_liftInner_iff.mpr
        ⟨he_ne_d, Nat.zero_le _, hhi⟩
      have he1T : e₁ ∈ (splitDiagonalEquiv d ⟨T, hd⟩).1.diagonals :=
        (mem_splitDiagonalEquiv_fst_iff hd).mpr (he₁.symm ▸ hmem)
      refine ⟨e₁, he1T, ?_⟩
      have h1 := congrArg (·.lo.val) he₁; have h2 := congrArg (·.hi.val) he₁
      simp only [PolygonDiagonal.liftInner_lo, PolygonDiagonal.liftInner_hi,
        show d.lo.val = 0 from rfl] at h1 h2
      ext <;> [exact h1; exact h2]

private lemma leftCap_pulled {n : ℕ} (T : PolygonTriangulation n) (r k : ℕ)
    (hk : 2 ≤ k) (hkn : k + 2 ≤ n)
    (hd : (⟨⟨0, by omega⟩, ⟨k, by omega⟩, by dsimp only; omega, by dsimp only; omega⟩ :
      PolygonDiagonal n) ∈ (rotate^[r] T).diagonals) :
    let T₀ := rotate^[r] T
    let ρ : Fin n ≃ Fin n := (PolygonDiagonal.edgeRotateEquiv n) ^ r
    let U₀ : Finset (Fin n) := Finset.univ.filter fun e : Fin n ↦ e.val ≤ k ∨ e.val = n - 1
    let U : Finset (Fin n) := U₀.image ρ.symm
    let T_sub : PolygonTriangulation (k + 2) := leftCapTriangulation T₀ hk hkn hd
    ∃ e : Fin (k + 2) ≃ U,
      T_sub.internalTriangleCount = (T₀.internalTriangles.filter fun Δ ↦ Δ.v2.val ≤ k).card ∧
      T.diagonalQuadruples.filter (· ⊆ U) =
        T_sub.diagonalQuadruples.image (fun A ↦ A.image (fun j ↦ (e j : Fin n))) ∧
      (T.diagonalQuadruples.filter (· ⊆ U)).card = k - 1 := by
  intro T₀ ρ U₀ U T_sub
  have hint : T_sub.internalTriangleCount =
      (T₀.internalTriangles.filter fun Δ ↦ Δ.v2.val ≤ k).card := by
    let embFun : PolygonTriangle (k + 2) → PolygonTriangle n := fun Δ ↦
      ⟨⟨Δ.v0.val, by have := Δ.v0.isLt; omega⟩, ⟨Δ.v1.val, by have := Δ.v1.isLt; omega⟩,
       ⟨Δ.v2.val, by have := Δ.v2.isLt; omega⟩, Δ.v0_lt_v1, Δ.v1_lt_v2⟩
    have hemb_inj : Function.Injective embFun := fun Δ₁ Δ₂ h ↦ by
      have h0 := congrArg (·.v0.val) h; have h1 := congrArg (·.v1.val) h
      have h2 := congrArg (·.v2.val) h; ext <;> [exact h0; exact h1; exact h2]
    have hmap : T_sub.internalTriangles.image embFun =
        T₀.internalTriangles.filter fun Δ ↦ Δ.v2.val ≤ k := by
      ext Δ; simp only [Finset.mem_image, Finset.mem_filter, mem_internalTriangles_iff,
        mem_triangles_iff]
      constructor
      · rintro ⟨Δ', ⟨hΔ'T, hΔ'I⟩, rfl⟩
        have hI' := PolygonTriangle.isInternal_iff.mp hΔ'I
        have h01 := hI'.1; have h12 := hI'.2.1
        obtain ⟨_, h01m⟩ := (mem_leftCapTriangulation_iff T₀ hk hkn hd (Δ'.diag01 hΔ'I)).mp
          (PolygonTriangle.diag01_mem hΔ'T hΔ'I)
        obtain ⟨_, h12m⟩ := (mem_leftCapTriangulation_iff T₀ hk hkn hd (Δ'.diag12 hΔ'I)).mp
          (PolygonTriangle.diag12_mem hΔ'T hΔ'I)
        obtain ⟨h2k, h02m⟩ := (mem_leftCapTriangulation_iff T₀ hk hkn hd (Δ'.diag02 hΔ'I)).mp
          (PolygonTriangle.diag02_mem hΔ'T hΔ'I)
        rw [PolygonTriangle.diag02_hi] at h2k
        refine ⟨⟨PolygonTriangle.mem_iff.mpr ⟨PolygonTriangle.isSide_iff.mpr
            (Or.inr (Or.inr ⟨_, h01m, by ext; simp [embFun], by ext; simp [embFun]⟩)),
          PolygonTriangle.isSide_iff.mpr
            (Or.inr (Or.inr ⟨_, h12m, by ext; simp [embFun], by ext; simp [embFun]⟩)),
          PolygonTriangle.isSide_iff.mpr
            (Or.inr (Or.inr ⟨_, h02m, by ext; simp [embFun], by ext; simp [embFun]⟩))⟩,
          PolygonTriangle.isInternal_iff.mpr
            ⟨h01, h12, by change ¬ (Δ'.v0.val = 0 ∧ Δ'.v2.val + 1 = n); omega⟩⟩, h2k⟩
      · rintro ⟨⟨hΔT, hΔI⟩, h2le⟩
        have hI0 := PolygonTriangle.isInternal_iff.mp hΔI
        have h01 := hI0.1; have h12 := hI0.2.1
        let Δ' : PolygonTriangle (k + 2) :=
          ⟨⟨Δ.v0.val, by omega⟩, ⟨Δ.v1.val, by omega⟩, ⟨Δ.v2.val, by omega⟩,
           Fin.lt_def.mpr (by dsimp only; omega), Fin.lt_def.mpr (by dsimp only; omega)⟩
        have hI' : Δ'.IsInternal :=
          PolygonTriangle.isInternal_iff.mpr ⟨h01, h12, by dsimp [Δ']; omega⟩
        have hside : ∀ (a b : Fin (k + 2)) (d' : PolygonDiagonal (k + 2)) (dn : PolygonDiagonal n),
            d'.lo = a → d'.hi = b → dn.lo.val = a.val → dn.hi.val = b.val → b.val ≤ k →
            dn ∈ T₀.diagonals → PolygonTriangle.IsSide T_sub a b :=
          fun a b d' dn h1 h2 h3 h4 hbk hdn ↦ PolygonTriangle.isSide_iff.mpr
            (Or.inr (Or.inr ⟨d', (mem_leftCapTriangulation_iff T₀ hk hkn hd d').mpr
              ⟨by rw [h2]; exact hbk, by
                convert hdn using 1; ext <;> dsimp only <;> [rw [h1, h3]; rw [h2, h4]]⟩, h1, h2⟩))
        refine ⟨Δ', ⟨PolygonTriangle.mem_iff.mpr
          ⟨hside _ _ (Δ'.diag01 hI') (Δ.diag01 hΔI)
              (by simp) (by simp) (by simp [Δ']) (by simp [Δ'])
              (by dsimp [Δ']; omega) (PolygonTriangle.diag01_mem hΔT hΔI),
            hside _ _ (Δ'.diag12 hI') (Δ.diag12 hΔI)
              (by simp) (by simp) (by simp [Δ']) (by simp [Δ'])
              (by dsimp [Δ']; omega) (PolygonTriangle.diag12_mem hΔT hΔI),
            hside _ _ (Δ'.diag02 hI') (Δ.diag02 hΔI)
              (by simp) (by simp) (by simp [Δ']) (by simp [Δ'])
              (by dsimp [Δ']; omega) (PolygonTriangle.diag02_mem hΔT hΔI)⟩, hI'⟩,
          by ext <;> rfl⟩
    rw [internalTriangleCount_def, ← Finset.card_image_of_injective _ hemb_inj, hmap]
  let toU₀ (j : Fin (k + 2)) : U₀ :=
    ⟨⟨if j.val = k + 1 then n - 1 else j.val, by have := j.isLt; split_ifs <;> omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := j.isLt; dsimp only; split_ifs <;> omega⟩⟩
  let fromU₀ (x : U₀) : Fin (k + 2) :=
    ⟨if x.val.val = n - 1 then k + 1 else x.val.val, by
      have hx := (Finset.mem_filter.mp x.property).2; split_ifs <;> omega⟩
  let e₀ : Fin (k + 2) ≃ U₀ :=
    { toFun := toU₀, invFun := fromU₀
      left_inv := fun j ↦ by have := j.isLt; ext; dsimp only [toU₀, fromU₀]; split_ifs <;> omega
      right_inv := fun x ↦ by
        have hx := (Finset.mem_filter.mp x.property).2
        apply Subtype.ext; ext; dsimp only [toU₀, fromU₀]; split_ifs <;> omega }
  have he₀_val : ∀ j : Fin (k + 2),
      (e₀ j : Fin n).val = if j.val = k + 1 then n - 1 else j.val := fun _ ↦ rfl
  have he₀s_val : ∀ x : U₀,
      (e₀.symm x).val = if x.val.val = n - 1 then k + 1 else x.val.val := fun _ ↦ rfl
  have himg₀ : ∀ d (hd' : d ∈ T_sub.diagonals),
      (PolygonDiagonal.incidentEdges d).image (fun j ↦ (e₀ j : Fin n)) =
        PolygonDiagonal.incidentEdges (⟨⟨d.lo.val, by have := d.lo.isLt; omega⟩,
          ⟨d.hi.val, by have := d.hi.isLt; omega⟩,
          d.lo_add_one_lt_hi, by
            have := ((mem_leftCapTriangulation_iff T₀ hk hkn hd d).mp hd').1
            dsimp only; omega⟩ : PolygonDiagonal n) := by
    intro d hd'
    have hhi : d.hi.val ≤ k := ((mem_leftCapTriangulation_iff T₀ hk hkn hd d).mp hd').1
    have hd1 := d.lo_add_one_lt_hi; ext x
    simp only [Finset.mem_image, PolygonDiagonal.mem_incidentEdges_iff]
    constructor
    · rintro ⟨j, hj, rfl⟩
      simp only [Fin.ext_iff, PolygonDiagonal.prevEdge_val, he₀_val] at hj ⊢
      have := j.isLt; split_ifs at hj ⊢ <;> omega
    · intro hx
      have hxU : x ∈ U₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp only [Fin.ext_iff, PolygonDiagonal.prevEdge_val] at hx; split_ifs at hx <;> omega⟩
      refine ⟨e₀.symm ⟨x, hxU⟩, ?_, congrArg Subtype.val (e₀.apply_symm_apply ⟨x, hxU⟩)⟩
      simp only [Fin.ext_iff, PolygonDiagonal.prevEdge_val, he₀s_val] at hx ⊢
      split_ifs at hx ⊢ <;> omega
  have hQ₀ : T₀.diagonalQuadruples.filter (· ⊆ U₀) =
      T_sub.diagonalQuadruples.image (fun A ↦ A.image (fun j ↦ (e₀ j : Fin n))) := by
    ext S; simp only [Finset.mem_filter, mem_diagonalQuadruples_iff, Finset.mem_image]
    constructor
    · rintro ⟨⟨d, hdT, rfl⟩, hsub⟩
      have hhi : d.hi.val ≤ k := by
        have hd1 := d.lo_add_one_lt_hi; have := d.hi.isLt; have hd3 := d.not_wrap
        have hnc := T₀.not_crosses_of_mem hd hdT; rw [PolygonDiagonal.crosses_iff] at hnc
        dsimp only at hnc
        have h1 := (Finset.mem_filter.mp (hsub (PolygonDiagonal.mem_incidentEdges_iff.mpr
          (Or.inr (Or.inr (Or.inr rfl)))))).2
        have h2 := (Finset.mem_filter.mp (hsub (PolygonDiagonal.mem_incidentEdges_iff.mpr
          (Or.inr (Or.inr (Or.inl rfl)))))).2
        simp only [PolygonDiagonal.prevEdge_val] at h2; split_ifs at h2 <;> omega
      let d' : PolygonDiagonal (k + 2) :=
        ⟨⟨d.lo.val, by have := d.lo_add_one_lt_hi; omega⟩, ⟨d.hi.val, by omega⟩,
         d.lo_add_one_lt_hi, by dsimp only; omega⟩
      have hd' : d' ∈ T_sub.diagonals :=
        (mem_leftCapTriangulation_iff T₀ hk hkn hd d').mpr ⟨hhi, by convert hdT using 1⟩
      exact ⟨PolygonDiagonal.incidentEdges d', ⟨d', hd', rfl⟩, himg₀ d' hd'⟩
    · rintro ⟨_, ⟨d', hd', rfl⟩, rfl⟩
      obtain ⟨_, hmem⟩ := (mem_leftCapTriangulation_iff T₀ hk hkn hd d').mp hd'
      rw [himg₀ d' hd']; refine ⟨⟨_, hmem, rfl⟩, ?_⟩
      rw [← himg₀ d' hd']; intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx; exact (e₀ j).property
  let mkSub : U₀ ≃ U :=
    { toFun := fun x ↦ ⟨ρ.symm x.val, Finset.mem_image_of_mem _ x.property⟩
      invFun := fun y ↦ ⟨ρ y.val, by
        obtain ⟨b, hb, hby⟩ := Finset.mem_image.mp y.property; simpa [← hby] using hb⟩
      left_inv := fun x ↦ Subtype.ext (ρ.apply_symm_apply x.val)
      right_inv := fun y ↦ Subtype.ext (ρ.symm_apply_apply y.val) }
  let e : Fin (k + 2) ≃ U := e₀.trans mkSub
  have hQ_T₀ : T₀.diagonalQuadruples = T.diagonalQuadruples.image (Finset.image ρ) := by
    rw [rotate_iterate_quadruples]; exact Finset.image_congr fun A _ ↦
      Finset.image_congr fun x _ ↦ (edgeRotateEquiv_pow_apply r x).symm
  have hsub_iff : ∀ S : Finset (Fin n), S ⊆ U ↔ S.image ρ ⊆ U₀ := fun S ↦
    ⟨fun h x hx ↦ by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp (h ha); simpa [← hab] using hb,
    fun h a ha ↦ Finset.mem_image.mpr ⟨ρ a, h (Finset.mem_image_of_mem ρ ha), ρ.symm_apply_apply a⟩⟩
  have hQ : T.diagonalQuadruples.filter (· ⊆ U) =
      T_sub.diagonalQuadruples.image (fun A ↦ A.image (fun j ↦ (e j : Fin n))) := by
    ext S; simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hST, hsub⟩
      have hmem : S.image ρ ∈ T₀.diagonalQuadruples.filter (· ⊆ U₀) :=
        Finset.mem_filter.mpr ⟨by rw [hQ_T₀]; exact Finset.mem_image_of_mem _ hST,
          (hsub_iff S).mp hsub⟩
      rw [hQ₀] at hmem; obtain ⟨A, hA, hAS⟩ := Finset.mem_image.mp hmem
      refine ⟨A, hA, ?_⟩
      have hback : (S.image ρ).image ρ.symm = S := by rw [Finset.image_image]; simp
      rw [← hback, ← hAS, Finset.image_image]; rfl
    · rintro ⟨A, hA, rfl⟩
      have hmem : A.image (fun j ↦ (e₀ j : Fin n)) ∈ T₀.diagonalQuadruples.filter (· ⊆ U₀) :=
        hQ₀ ▸ Finset.mem_image_of_mem _ hA
      obtain ⟨hAT₀, _⟩ := Finset.mem_filter.mp hmem
      rw [hQ_T₀] at hAT₀; obtain ⟨S₀, hS₀, hS₀eq⟩ := Finset.mem_image.mp hAT₀
      have hSeq : A.image (fun j ↦ (e j : Fin n)) = S₀ := by
        have hback : (S₀.image ρ).image ρ.symm = S₀ := by rw [Finset.image_image]; simp
        rw [← hback, hS₀eq, Finset.image_image]; rfl
      exact ⟨hSeq ▸ hS₀, fun x hx ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx; exact (e j).property⟩
  have hcard : (T.diagonalQuadruples.filter (· ⊆ U)).card = k - 1 := by
    rw [hQ, Finset.card_image_of_injective, T_sub.card_diagonalQuadruples]
    · omega
    · intro A B hAB
      have hinj : Function.Injective (fun j : Fin (k + 2) ↦ (e j : Fin n)) :=
        Subtype.val_injective.comp e.injective
      ext j; have hm := Finset.ext_iff.mp hAB (e j : Fin n)
      simp only [Finset.mem_image, hinj.eq_iff, exists_eq_right] at hm; exact hm
  exact ⟨e, hint, hQ, hcard⟩

private lemma leftCap_pulled_cast {n m : ℕ} (T : PolygonTriangulation n) (r k : ℕ)
    (hk : 2 ≤ k) (hkn : k + 2 ≤ n)
    (hd : (⟨⟨0, by omega⟩, ⟨k, by omega⟩, by dsimp only; omega, by dsimp only; omega⟩ :
      PolygonDiagonal n) ∈ (rotate^[r] T).diagonals)
    (hm : m = k + 2) (W : Finset (Fin n))
    (hW : W = (Finset.univ.filter fun e : Fin n ↦ e.val ≤ k ∨ e.val = n - 1).image
      ((PolygonDiagonal.edgeRotateEquiv n ^ r : Equiv.Perm (Fin n)).symm : Fin n → Fin n)) :
    ∃ (T_sub : PolygonTriangulation m) (e : Fin m ≃ W),
      T_sub.internalTriangleCount =
        ((rotate^[r] T).internalTriangles.filter fun Δ ↦ Δ.v2.val ≤ k).card ∧
      T.diagonalQuadruples.filter (· ⊆ W) =
        T_sub.diagonalQuadruples.image (fun A ↦ A.image (fun j ↦ (e j : Fin n))) ∧
      (T.diagonalQuadruples.filter (· ⊆ W)).card = k - 1 := by
  subst hm; subst hW; exact ⟨_, leftCap_pulled T r k hk hkn hd⟩

/-! ### Binary Decomposition for Triangulations with No Internal Triangles -/

private def bdrySideCount {n : ℕ} (Δ : PolygonTriangle n) : ℕ :=
  (if Δ.v0.val + 1 = Δ.v1.val then 1 else 0) +
  (if Δ.v1.val + 1 = Δ.v2.val then 1 else 0) +
  (if Δ.v0.val = 0 ∧ Δ.v2.val + 1 = n then 1 else 0)

private lemma bdrySideCount_rotate {n : ℕ} (Δ : PolygonTriangle n) :
    bdrySideCount Δ.rotate = bdrySideCount Δ := by
  have := Δ.v0_lt_v1; have := Δ.v1_lt_v2
  have := Δ.v2.isLt; have ⟨r0, r1, r2⟩ := PolygonTriangle.rotate_vals Δ
  have hI : ∀ {P Q : Prop} [Decidable P] [Decidable Q], (P ↔ Q) →
      (if P then (1 : ℕ) else 0) = if Q then 1 else 0 := fun h ↦ by simp [h]
  dsimp only [bdrySideCount]; by_cases h : Δ.v2.val + 1 < n
  · simp only [h, ite_true] at r0 r1 r2; rw [r0, r1, r2]
    rw [hI (by omega : Δ.v0.val + 1 + 1 = Δ.v1.val + 1 ↔ Δ.v0.val + 1 = Δ.v1.val),
      hI (by omega : Δ.v1.val + 1 + 1 = Δ.v2.val + 1 ↔ Δ.v1.val + 1 = Δ.v2.val),
      hI (by omega :
        Δ.v0.val + 1 = 0 ∧ Δ.v2.val + 1 + 1 = n ↔ Δ.v0.val = 0 ∧ Δ.v2.val + 1 = n)]
  · simp only [h, ite_false] at r0 r1 r2; rw [r0, r1, r2]
    rw [hI (by omega : 0 + 1 = Δ.v0.val + 1 ↔ Δ.v0.val = 0 ∧ Δ.v2.val + 1 = n),
      hI (by omega : Δ.v0.val + 1 + 1 = Δ.v1.val + 1 ↔ Δ.v0.val + 1 = Δ.v1.val),
      hI (by omega : 0 = 0 ∧ Δ.v1.val + 1 + 1 = n ↔ Δ.v1.val + 1 = Δ.v2.val)]; omega

private lemma rotate_boundary_edge {n : ℕ} (Δ : PolygonTriangle n) (e : Fin n)
    (he : (Δ.v0.val + 1 = Δ.v1.val ∧ e = Δ.v0) ∨ (Δ.v1.val + 1 = Δ.v2.val ∧ e = Δ.v1) ∨
      (Δ.v0.val = 0 ∧ Δ.v2.val + 1 = n ∧ e.val = n - 1)) :
    (Δ.rotate.v0.val + 1 = Δ.rotate.v1.val ∧ PolygonDiagonal.edgeRotate e = Δ.rotate.v0) ∨
    (Δ.rotate.v1.val + 1 = Δ.rotate.v2.val ∧ PolygonDiagonal.edgeRotate e = Δ.rotate.v1) ∨
    (Δ.rotate.v0.val = 0 ∧ Δ.rotate.v2.val + 1 = n ∧
      (PolygonDiagonal.edgeRotate e).val = n - 1) := by
  have ⟨r0, r1, r2⟩ := PolygonTriangle.rotate_vals Δ
  have := Δ.v0_lt_v1; have := Δ.v1_lt_v2
  have := Δ.v2.isLt; have hel := e.isLt
  rcases he with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h0, h2, hev⟩
  · have hlt : Δ.v0.val + 1 < n := by omega
    by_cases h2lt : Δ.v2.val + 1 < n <;> simp only [h2lt, ite_true, ite_false] at r0 r1 r2
    · exact Or.inl ⟨by omega,
        Fin.ext (by simp only [PolygonDiagonal.edgeRotate_val, hlt, ite_true, r0])⟩
    · exact Or.inr (Or.inl ⟨by omega,
        Fin.ext (by simp only [PolygonDiagonal.edgeRotate_val, hlt, ite_true, r1])⟩)
  · have hlt : Δ.v1.val + 1 < n := by omega
    by_cases h2lt : Δ.v2.val + 1 < n <;> simp only [h2lt, ite_true, ite_false] at r0 r1 r2
    · exact Or.inr (Or.inl ⟨by omega,
        Fin.ext (by simp only [PolygonDiagonal.edgeRotate_val, hlt, ite_true, r1])⟩)
    · exact Or.inr (Or.inr ⟨r0, by omega, by
        simp only [PolygonDiagonal.edgeRotate_val, hlt, ite_true]; omega⟩)
  · have hlt : ¬ (e.val + 1 < n) := by omega
    have h2lt : ¬ (Δ.v2.val + 1 < n) := by omega
    simp only [h2lt, ite_false] at r0 r1 r2
    exact Or.inl ⟨by omega,
      Fin.ext (by simp only [PolygonDiagonal.edgeRotate_val, hlt, ite_false, r0])⟩

private lemma eq_of_mem_triangles_edge {n : ℕ} (T : PolygonTriangulation n) (e : Fin n)
    {Δ₁ Δ₂ : PolygonTriangle n} (h₁ : Δ₁.Mem T) (h₂ : Δ₂.Mem T)
    (he₁ : (Δ₁.v0.val + 1 = Δ₁.v1.val ∧ e = Δ₁.v0) ∨ (Δ₁.v1.val + 1 = Δ₁.v2.val ∧ e = Δ₁.v1) ∨
      (Δ₁.v0.val = 0 ∧ Δ₁.v2.val + 1 = n ∧ e.val = n - 1))
    (he₂ : (Δ₂.v0.val + 1 = Δ₂.v1.val ∧ e = Δ₂.v0) ∨ (Δ₂.v1.val + 1 = Δ₂.v2.val ∧ e = Δ₂.v1) ∨
      (Δ₂.v0.val = 0 ∧ Δ₂.v2.val + 1 = n ∧ e.val = n - 1)) : Δ₁ = Δ₂ := by
  suffices ∀ (m : ℕ) (e : Fin n) (T' : PolygonTriangulation n) (Δa Δb : PolygonTriangle n),
      n - 1 - e.val = m → Δa.Mem T' → Δb.Mem T' →
      ((Δa.v0.val + 1 = Δa.v1.val ∧ e = Δa.v0) ∨ (Δa.v1.val + 1 = Δa.v2.val ∧ e = Δa.v1) ∨
        (Δa.v0.val = 0 ∧ Δa.v2.val + 1 = n ∧ e.val = n - 1)) →
      ((Δb.v0.val + 1 = Δb.v1.val ∧ e = Δb.v0) ∨ (Δb.v1.val + 1 = Δb.v2.val ∧ e = Δb.v1) ∨
        (Δb.v0.val = 0 ∧ Δb.v2.val + 1 = n ∧ e.val = n - 1)) →
      Δa = Δb from this (n - 1 - e.val) e T Δ₁ Δ₂ rfl h₁ h₂ he₁ he₂
  intro m; induction m with
  | zero =>
    intro e T' Δa Δb hm ha hb hea heb; have := e.isLt
    have : Δa.v0.val < Δa.v1.val := Δa.v0_lt_v1; have : Δa.v1.val < Δa.v2.val := Δa.v1_lt_v2
    have := Δa.v2.isLt
    have : Δb.v0.val < Δb.v1.val := Δb.v0_lt_v1; have : Δb.v1.val < Δb.v2.val := Δb.v1_lt_v2
    have := Δb.v2.isLt
    rcases hea with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨ha0, ha2, _⟩ <;> try omega
    rcases heb with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hb0, hb2, _⟩ <;> try omega
    by_contra hne
    have hv1 : Δa.v1.val ≠ Δb.v1.val := fun hv ↦
      hne (PolygonTriangle.ext (Fin.ext (by omega)) (Fin.ext hv) (Fin.ext (by omega)))
    have hcross : ∀ (u w : PolygonTriangle n), u.Mem T' → w.Mem T' →
        u.v0.val = 0 → u.v2.val + 1 = n → w.v0.val = 0 → w.v2.val + 1 = n →
        u.v1.val < w.v1.val → False := by
      intro u w hu hw hu0 hu2 hw0 hw2 hlt
      have : u.v0.val < u.v1.val := u.v0_lt_v1; have : u.v1.val < u.v2.val := u.v1_lt_v2
      have : w.v0.val < w.v1.val := w.v0_lt_v1; have : w.v1.val < w.v2.val := w.v1_lt_v2
      rcases PolygonTriangle.isSide_iff.mp (PolygonTriangle.mem_iff.mp hu).2.1 with
        _ | ⟨_, _⟩ | ⟨du, hdu, hdulo, hduhi⟩ <;> try omega
      rcases PolygonTriangle.isSide_iff.mp (PolygonTriangle.mem_iff.mp hw).1 with
        _ | ⟨_, _⟩ | ⟨dw, hdw, hdwlo, hdwhi⟩ <;> try omega
      exact T'.not_crosses_of_mem hdu hdw (PolygonDiagonal.crosses_iff.mpr (Or.inr
        ⟨by rw [congrArg Fin.val hdwlo, congrArg Fin.val hdulo]; omega,
         by rw [congrArg Fin.val hdulo, congrArg Fin.val hdwhi]; omega,
         by rw [congrArg Fin.val hdwhi, congrArg Fin.val hduhi]; omega⟩))
    rcases lt_or_gt_of_ne hv1 with hlt | hlt
    · exact hcross Δa Δb ha hb ha0 ha2 hb0 hb2 hlt
    · exact hcross Δb Δa hb ha hb0 hb2 ha0 ha2 hlt
  | succ m ih =>
    intro e T' Δa Δb hm ha hb hea heb; have := e.isLt
    have hnext : n - 1 - (PolygonDiagonal.edgeRotate e).val = m := by
      rw [PolygonDiagonal.edgeRotate_val]; split_ifs <;> omega
    exact (PolygonTriangle.rotateEquiv n).injective (by
      simpa only [PolygonTriangle.rotateEquiv_apply] using
        ih (PolygonDiagonal.edgeRotate e) T'.rotate Δa.rotate Δb.rotate hnext
          (PolygonTriangle.mem_rotate_iff.mpr ha) (PolygonTriangle.mem_rotate_iff.mpr hb)
          (rotate_boundary_edge Δa e hea) (rotate_boundary_edge Δb e heb))

private lemma exists_base_split_of_internal_eq_zero {n : ℕ} (hn : 5 ≤ n)
    (T : PolygonTriangulation n) (hI : T.internalTriangleCount = 0) :
    ∃ (r k : ℕ) (_ : 2 ≤ k) (_ : k + 2 ≤ n - 1),
      (⟨⟨0, by omega⟩, ⟨k, by omega⟩, by dsimp only; omega, by dsimp only; omega⟩ :
        PolygonDiagonal n) ∈ (rotate^[r] T).diagonals ∧
      (⟨⟨k, by omega⟩, ⟨n - 1, by omega⟩, by dsimp only; omega, by dsimp only; omega⟩ :
        PolygonDiagonal n) ∈ (rotate^[r] T).diagonals := by
  have hcard_tri : T.triangles.card = n - 2 := T.card_triangles (by omega)
  let edgeOf : PolygonTriangle n → Finset (Fin n) := fun Δ ↦
    (if Δ.v0.val + 1 = Δ.v1.val then {Δ.v0} else ∅) ∪
    (if Δ.v1.val + 1 = Δ.v2.val then {Δ.v1} else ∅) ∪
    (if Δ.v0.val = 0 ∧ Δ.v2.val + 1 = n then {⟨n - 1, by omega⟩} else ∅)
  have hcard_edgeOf : ∀ Δ : PolygonTriangle n, (edgeOf Δ).card = bdrySideCount Δ := by
    intro Δ; have : Δ.v0.val < Δ.v1.val := Δ.v0_lt_v1
    have : Δ.v1.val < Δ.v2.val := Δ.v1_lt_v2; have := Δ.v2.isLt
    dsimp only [edgeOf, bdrySideCount]; split_ifs
    all_goals try simp only [Finset.empty_union, Finset.union_empty, Finset.card_empty,
      Finset.card_singleton]
    · rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
        Finset.card_singleton, Finset.card_singleton, Finset.card_singleton]
      · exact Finset.disjoint_singleton.mpr (Fin.ne_of_val_ne (by omega))
      · exact Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
          simp only [Finset.mem_union, Finset.mem_singleton, Fin.ext_iff] at hx1 hx2; omega
    · rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton.mpr
        (Fin.ne_of_val_ne (by omega))), Finset.card_singleton, Finset.card_singleton]
    · rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton.mpr
        (Fin.ne_of_val_ne (by dsimp only; omega))), Finset.card_singleton, Finset.card_singleton]
    · rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton.mpr
        (Fin.ne_of_val_ne (by dsimp only; omega))), Finset.card_singleton, Finset.card_singleton]
  have hnot_all_ge2 : ∃ Δ ∈ T.triangles, bdrySideCount Δ ≤ 1 := by
    by_contra hall; push Not at hall
    have hdisj : (T.triangles : Set (PolygonTriangle n)).PairwiseDisjoint edgeOf := by
      intro Δ₁ hΔ₁ Δ₂ hΔ₂ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro e he₁ he₂
      have hspec : ∀ (Δ : PolygonTriangle n), e ∈ edgeOf Δ →
          (Δ.v0.val + 1 = Δ.v1.val ∧ e = Δ.v0) ∨ (Δ.v1.val + 1 = Δ.v2.val ∧ e = Δ.v1) ∨
          (Δ.v0.val = 0 ∧ Δ.v2.val + 1 = n ∧ e.val = n - 1) := fun Δ ha ↦ by
        dsimp only [edgeOf] at ha; simp only [Finset.mem_union] at ha
        rcases ha with (ha | ha) | ha <;> split_ifs at ha with hc
        exacts [Or.inl ⟨hc, Finset.mem_singleton.mp ha⟩, absurd ha (Finset.notMem_empty _),
          Or.inr (Or.inl ⟨hc, Finset.mem_singleton.mp ha⟩), absurd ha (Finset.notMem_empty _),
          Or.inr (Or.inr ⟨hc.1, hc.2, by rw [Finset.mem_singleton.mp ha]⟩),
          absurd ha (Finset.notMem_empty _)]
      exact hne (eq_of_mem_triangles_edge T e (mem_triangles_iff.mp hΔ₁) (mem_triangles_iff.mp hΔ₂)
        (hspec Δ₁ he₁) (hspec Δ₂ he₂))
    have hsum_ge : 2 * (n - 2) ≤ ∑ Δ ∈ T.triangles, (edgeOf Δ).card :=
      calc 2 * (n - 2) = T.triangles.card * 2 := by rw [hcard_tri, mul_comm]
        _ = ∑ _Δ ∈ T.triangles, 2 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ Δ ∈ T.triangles, (edgeOf Δ).card :=
          Finset.sum_le_sum fun Δ hΔ ↦ (hcard_edgeOf Δ).symm ▸ hall Δ hΔ
    have hsum_le : ∑ Δ ∈ T.triangles, (edgeOf Δ).card ≤ n :=
      calc ∑ Δ ∈ T.triangles, (edgeOf Δ).card
          = (T.triangles.biUnion edgeOf).card := (Finset.card_biUnion hdisj).symm
        _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = n := Fintype.card_fin n
    omega
  obtain ⟨Δ, hΔT, hble⟩ := hnot_all_ge2
  have hnotI : ¬ Δ.IsInternal := fun hInt ↦ by
    have : 0 < T.internalTriangleCount := by
      rw [internalTriangleCount_def]
      exact Finset.card_pos.mpr ⟨Δ, mem_internalTriangles_iff.mpr ⟨hΔT, hInt⟩⟩
    omega
  have : Δ.v0.val < Δ.v1.val := Δ.v0_lt_v1; have : Δ.v1.val < Δ.v2.val := Δ.v1_lt_v2
  have := Δ.v2.isLt
  have hbeq : bdrySideCount Δ = 1 := by
    rw [PolygonTriangle.isInternal_iff] at hnotI; dsimp only [bdrySideCount] at hble ⊢
    split_ifs at hble ⊢ <;> omega
  obtain ⟨e₀, he₀⟩ : ∃ e : Fin n, (Δ.v0.val + 1 = Δ.v1.val ∧ e = Δ.v0) ∨
      (Δ.v1.val + 1 = Δ.v2.val ∧ e = Δ.v1) ∨
      (Δ.v0.val = 0 ∧ Δ.v2.val + 1 = n ∧ e.val = n - 1) := by
    by_cases h1 : Δ.v0.val + 1 = Δ.v1.val
    · exact ⟨Δ.v0, Or.inl ⟨h1, rfl⟩⟩
    · by_cases h2 : Δ.v1.val + 1 = Δ.v2.val
      · exact ⟨Δ.v1, Or.inr (Or.inl ⟨h2, rfl⟩)⟩
      · have h3 : Δ.v0.val = 0 ∧ Δ.v2.val + 1 = n := by
          dsimp only [bdrySideCount] at hbeq
          split_ifs at hbeq
          omega
        exact ⟨⟨n - 1, by omega⟩, Or.inr (Or.inr ⟨h3.1, h3.2, rfl⟩)⟩
  have hrot_base : ∀ (m : ℕ) (e : Fin n) (T' : PolygonTriangulation n) (Δ' : PolygonTriangle n),
      n - 1 - e.val = m → Δ'.Mem T' → bdrySideCount Δ' = 1 →
      ((Δ'.v0.val + 1 = Δ'.v1.val ∧ e = Δ'.v0) ∨ (Δ'.v1.val + 1 = Δ'.v2.val ∧ e = Δ'.v1) ∨
        (Δ'.v0.val = 0 ∧ Δ'.v2.val + 1 = n ∧ e.val = n - 1)) →
      ∃ r : ℕ, ∃ Δ'' : PolygonTriangle n, Δ''.Mem (rotate^[r] T') ∧
        Δ''.v0.val = 0 ∧ Δ''.v2.val + 1 = n ∧ 2 ≤ Δ''.v1.val ∧ Δ''.v1.val + 2 ≤ n - 1 := by
    intro m; induction m with
    | zero =>
      intro e T' Δ' hm hΔ' hbc he'; have := e.isLt
      have := Δ'.v0_lt_v1; have := Δ'.v1_lt_v2; have := Δ'.v2.isLt
      rcases he' with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨h0, h2, _⟩ <;> try omega
      dsimp only [bdrySideCount] at hbc
      have : ¬ (Δ'.v0.val + 1 = Δ'.v1.val) ∧ ¬ (Δ'.v1.val + 1 = Δ'.v2.val) := by
        split_ifs at hbc <;> omega
      exact ⟨0, Δ', hΔ', h0, h2, by omega, by omega⟩
    | succ m ih =>
      intro e T' Δ' hm hΔ' hbc he'; have := e.isLt
      have hnext : n - 1 - (PolygonDiagonal.edgeRotate e).val = m := by
        rw [PolygonDiagonal.edgeRotate_val]; split_ifs <;> omega
      obtain ⟨r, Δ'', hΔ''⟩ := ih (PolygonDiagonal.edgeRotate e) T'.rotate Δ'.rotate hnext
        (PolygonTriangle.mem_rotate_iff.mpr hΔ')
        ((bdrySideCount_rotate Δ').trans hbc) (rotate_boundary_edge Δ' e he')
      exact ⟨r + 1, Δ'', by simpa only [Function.iterate_succ_apply] using hΔ''.1, hΔ''.2⟩
  obtain ⟨r, Δ', hΔ'm, hv0, hv2, hv1lo, hv1hi⟩ :=
    hrot_base (n - 1 - e₀.val) e₀ T Δ rfl (mem_triangles_iff.mp hΔT) hbeq he₀
  refine ⟨r, Δ'.v1.val, hv1lo, hv1hi, ?_, ?_⟩
  · rcases PolygonTriangle.isSide_iff.mp (PolygonTriangle.mem_iff.mp hΔ'm).1 with
      _ | ⟨_, _⟩ | ⟨d, hd, hlo, hhi⟩
    · omega
    · omega
    · convert hd using 1
      ext <;> [exact hv0.symm.trans (congrArg Fin.val hlo.symm); exact congrArg Fin.val hhi.symm]
  · rcases PolygonTriangle.isSide_iff.mp (PolygonTriangle.mem_iff.mp hΔ'm).2.1 with
      _ | ⟨_, _⟩ | ⟨d, hd, hlo, hhi⟩
    · omega
    · omega
    · convert hd using 1
      ext <;> [exact congrArg Fin.val hlo.symm;
        exact (by omega : n - 1 = Δ'.v2.val).trans (congrArg Fin.val hhi.symm)]

/-- Binary decomposition for triangulations with no internal triangles (for `5 ≤ n`):
there exist three pairwise distinct boundary edges `i₁, i₂, i₃`, two disjoint edge sets `X, Y`
disjoint from `{i₁, i₂, i₃}` partitioning `Fin n`, strictly smaller triangulations `T₁, T₂` with
no internal triangles, and edge bijections identifying the quadruples of `T` contained in
`{i₁, i₂, i₃} ∪ X` and `{i₁, i₂, i₃} ∪ Y` with those of `T₁` and `T₂`. -/
theorem exists_noInternal_binary_decomp {n : ℕ} (hn : 5 ≤ n) (T : PolygonTriangulation n)
    (hI : T.internalTriangleCount = 0) :
    ∃ (i₁ i₂ i₃ : Fin n) (X Y : Finset (Fin n)),
      i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ ∧
      Disjoint ({i₁, i₂, i₃} : Finset (Fin n)) X ∧
      Disjoint ({i₁, i₂, i₃} : Finset (Fin n)) Y ∧
      Disjoint X Y ∧
      ({i₁, i₂, i₃} : Finset (Fin n)) ∪ X ∪ Y = Finset.univ ∧
      X.card + 3 < n ∧ Y.card + 3 < n ∧
      (∀ S ∈ T.diagonalQuadruples, S ⊆ {i₁, i₂, i₃} ∪ X ∨ S ⊆ {i₁, i₂, i₃} ∪ Y) ∧
      ∃ (T₁ : PolygonTriangulation (X.card + 3)) (T₂ : PolygonTriangulation (Y.card + 3))
        (e₁ : Fin (X.card + 3) ≃ ({i₁, i₂, i₃} ∪ X : Finset (Fin n)))
        (e₂ : Fin (Y.card + 3) ≃ ({i₁, i₂, i₃} ∪ Y : Finset (Fin n))),
        T₁.internalTriangleCount = 0 ∧ T₂.internalTriangleCount = 0 ∧
        (T.diagonalQuadruples.filter (· ⊆ {i₁, i₂, i₃} ∪ X)).card = X.card ∧
        (T.diagonalQuadruples.filter (· ⊆ {i₁, i₂, i₃} ∪ Y)).card = Y.card ∧
        T.diagonalQuadruples.filter (· ⊆ {i₁, i₂, i₃} ∪ X) =
          T₁.diagonalQuadruples.image (fun A ↦ A.image (fun j ↦ (e₁ j : Fin n))) ∧
        T.diagonalQuadruples.filter (· ⊆ {i₁, i₂, i₃} ∪ Y) =
          T₂.diagonalQuadruples.image (fun A ↦ A.image (fun j ↦ (e₂ j : Fin n))) := by
  obtain ⟨r, k, hklo, hkhi, hdL, hdR⟩ := exists_base_split_of_internal_eq_zero hn T hI
  set T₀ := rotate^[r] T
  have hI₀ : T₀.internalTriangleCount = 0 := by rwa [internalTriangleCount_rotate_iterate]
  let ρ : Fin n ≃ Fin n := (PolygonDiagonal.edgeRotateEquiv n) ^ r
  have hρ_val : ∀ x : Fin n, (ρ x).val = (x.val + r) % n := fun x ↦ by
    change ((PolygonDiagonal.edgeRotateEquiv n ^ r) x).val = _
    rw [edgeRotateEquiv_pow_apply, edgeRotate_iterate_val]
  let j₁ : Fin n := ⟨n - 1, by omega⟩; let j₂ : Fin n := ⟨k - 1, by omega⟩
  let j₃ : Fin n := ⟨k, by omega⟩
  let X₀ : Finset (Fin n) := Finset.univ.filter fun e : Fin n ↦ 0 ≤ e.val ∧ e.val < k - 1
  let Y₀ : Finset (Fin n) := Finset.univ.filter fun e : Fin n ↦ k + 1 ≤ e.val ∧ e.val < n - 1
  let i₁ := ρ.symm j₁; let i₂ := ρ.symm j₂; let i₃ := ρ.symm j₃
  let X := X₀.image ρ.symm; let Y := Y₀.image ρ.symm
  have hXcard : X.card = k - 1 := by
    rw [Finset.card_image_of_injective _ ρ.symm.injective,
      card_filter_Ico 0 (k - 1) (by omega) (by omega)]; omega
  have hYcard : Y.card = n - 2 - k := by
    rw [Finset.card_image_of_injective _ ρ.symm.injective,
      card_filter_Ico (k + 1) (n - 1) (by omega) (by omega)]; omega
  have hj₁ : (ρ i₁).val = n - 1 := congrArg Fin.val (ρ.apply_symm_apply j₁)
  have hj₂ : (ρ i₂).val = k - 1 := congrArg Fin.val (ρ.apply_symm_apply j₂)
  have hj₃ : (ρ i₃).val = k := congrArg Fin.val (ρ.apply_symm_apply j₃)
  have hmem_X : ∀ x : Fin n, x ∈ ({i₁, i₂, i₃} : Finset (Fin n)) ∪ X ↔
      (ρ x).val ≤ k ∨ (ρ x).val = n - 1 := by
    intro x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and, X, X₀]
    have hlt := (ρ x).isLt
    constructor
    · rintro ((rfl | rfl | rfl) | ⟨y, hy, rfl⟩)
      · right; exact hj₁
      · left; omega
      · left; omega
      · left; rw [ρ.apply_symm_apply]; omega
    · intro h
      by_cases h1 : (ρ x).val < k - 1
      · exact Or.inr ⟨ρ x, ⟨Nat.zero_le _, h1⟩, ρ.symm_apply_apply x⟩
      · left; have hc : (ρ x).val = n - 1 ∨ (ρ x).val = k - 1 ∨ (ρ x).val = k := by omega
        rcases hc with h2 | h2 | h2
        · exact Or.inl (ρ.symm_apply_eq.mpr (Fin.ext h2.symm)).symm
        · exact Or.inr (Or.inl (ρ.symm_apply_eq.mpr (Fin.ext h2.symm)).symm)
        · exact Or.inr (Or.inr (ρ.symm_apply_eq.mpr (Fin.ext h2.symm)).symm)
  have hmem_Y : ∀ x : Fin n, x ∈ ({i₁, i₂, i₃} : Finset (Fin n)) ∪ Y ↔
      (ρ x).val = k - 1 ∨ k ≤ (ρ x).val := by
    intro x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and, Y, Y₀]
    have hlt := (ρ x).isLt
    constructor
    · rintro ((rfl | rfl | rfl) | ⟨y, hy, rfl⟩)
      · right; omega
      · left; exact hj₂
      · right; omega
      · right; rw [ρ.apply_symm_apply]; omega
    · intro h
      by_cases h1 : k + 1 ≤ (ρ x).val ∧ (ρ x).val < n - 1
      · exact Or.inr ⟨ρ x, h1, ρ.symm_apply_apply x⟩
      · left; have hc : (ρ x).val = n - 1 ∨ (ρ x).val = k - 1 ∨ (ρ x).val = k := by omega
        rcases hc with h2 | h2 | h2
        · exact Or.inl (ρ.symm_apply_eq.mpr (Fin.ext h2.symm)).symm
        · exact Or.inr (Or.inl (ρ.symm_apply_eq.mpr (Fin.ext h2.symm)).symm)
        · exact Or.inr (Or.inr (ρ.symm_apply_eq.mpr (Fin.ext h2.symm)).symm)
  have hW₁ : ({i₁, i₂, i₃} : Finset (Fin n)) ∪ X =
      (Finset.univ.filter fun e : Fin n ↦ e.val ≤ k ∨ e.val = n - 1).image ρ.symm := by
    ext x; rw [hmem_X, Finset.mem_image]
    exact ⟨fun h ↦ ⟨ρ x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, ρ.symm_apply_apply x⟩,
      fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx, ρ.apply_symm_apply]; exact (Finset.mem_filter.mp hy).2⟩
  let r₂ := (n - k) + r; let ρ₂ : Fin n ≃ Fin n := (PolygonDiagonal.edgeRotateEquiv n) ^ r₂
  have hρ₂_val : ∀ x : Fin n, (ρ₂ x).val = ((ρ x).val + (n - k)) % n := fun x ↦ by
    change ((PolygonDiagonal.edgeRotateEquiv n ^ r₂) x).val = _
    rw [edgeRotateEquiv_pow_apply, edgeRotate_iterate_val, hρ_val,
      show x.val + r₂ = (x.val + r) + (n - k) by omega, Nat.mod_add_mod]
  have hW₂ : ({i₁, i₂, i₃} : Finset (Fin n)) ∪ Y =
      (Finset.univ.filter fun e : Fin n ↦ e.val ≤ n - 1 - k ∨ e.val = n - 1).image ρ₂.symm := by
    ext x; rw [hmem_Y, Finset.mem_image]
    have hmod : (ρ₂ x).val = if k ≤ (ρ x).val then (ρ x).val - k else (ρ x).val + (n - k) := by
      rw [hρ₂_val]; exact add_sub_mod_eq (by omega) (ρ x).isLt
    have hiff : (ρ x).val = k - 1 ∨ k ≤ (ρ x).val ↔
        (ρ₂ x).val ≤ n - 1 - k ∨ (ρ₂ x).val = n - 1 := by rw [hmod]; split_ifs <;> omega
    rw [hiff]
    exact ⟨fun h ↦ ⟨ρ₂ x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, ρ₂.symm_apply_apply x⟩,
      fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx, ρ₂.apply_symm_apply]; exact (Finset.mem_filter.mp hy).2⟩
  have hdR₂ : (⟨⟨0, by omega⟩, ⟨n - 1 - k, by omega⟩, by dsimp only; omega,
      by dsimp only; omega⟩ : PolygonDiagonal n) ∈ (rotate^[r₂] T).diagonals := by
    rw [show r₂ = (n - k) + r from rfl, Function.iterate_add_apply]
    refine mem_rotate_iterate_of_endpoints hdR ?_
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    rw [show (k + (n - k)) % n = 0 by rw [show k + (n - k) = n by omega, Nat.mod_self],
      show (n - 1 + (n - k)) % n = n - 1 - k by
        rw [show n - 1 + (n - k) = (n - 1 - k) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]]
  obtain ⟨T₁, e₁, hI₁, hQ₁, hC₁⟩ :=
    leftCap_pulled_cast T r k hklo (by omega) hdL (by omega : X.card + 3 = k + 2) _ hW₁
  obtain ⟨T₂, e₂, hI₂, hQ₂, hC₂⟩ :=
    leftCap_pulled_cast T r₂ (n - 1 - k) (by omega) (by omega) hdR₂
      (by omega : Y.card + 3 = (n - 1 - k) + 2) _ hW₂
  have hI₀_empty : T₀.internalTriangles = ∅ := by
    rw [← Finset.card_eq_zero, ← internalTriangleCount_def]; exact hI₀
  have hI₂_empty : (rotate^[r₂] T).internalTriangles = ∅ := by
    rw [← Finset.card_eq_zero, ← internalTriangleCount_def, internalTriangleCount_rotate_iterate]
    exact hI
  refine ⟨i₁, i₂, i₃, X, Y,
    ρ.symm.injective.ne (by simp [j₁, j₂, Fin.ext_iff]; omega),
    ρ.symm.injective.ne (by simp [j₁, j₃, Fin.ext_iff]; omega),
    ρ.symm.injective.ne (by simp [j₂, j₃, Fin.ext_iff]; omega),
    ?_, ?_, ?_, ?_, by omega, by omega, ?_, T₁, T₂, e₁, e₂,
    by rw [hI₁, hI₀_empty, Finset.filter_empty, Finset.card_empty],
    by rw [hI₂, hI₂_empty, Finset.filter_empty, Finset.card_empty],
    by omega, by omega, hQ₁, hQ₂⟩
  · rw [Finset.disjoint_left]; intro x hx1 hx2
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx2; have hy' := (Finset.mem_filter.mp hy).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
    rcases hx1 with h | h | h <;> have := ρ.symm.injective h <;>
      simp [j₁, j₂, j₃, Fin.ext_iff] at this <;> omega
  · rw [Finset.disjoint_left]; intro x hx1 hx2
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx2; have hy' := (Finset.mem_filter.mp hy).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
    rcases hx1 with h | h | h <;> have := ρ.symm.injective h <;>
      simp [j₁, j₂, j₃, Fin.ext_iff] at this <;> omega
  · rw [Finset.disjoint_left]; intro x hx1 hx2
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨y₂, hy₂, heq⟩ := Finset.mem_image.mp hx2
    have := ρ.symm.injective heq; subst this
    have := (Finset.mem_filter.mp hy₁).2; have := (Finset.mem_filter.mp hy₂).2; omega
  · ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and, iff_true, X, Y, X₀, Y₀]
    have hlt := (ρ x).isLt
    by_cases h1 : (ρ x).val < k - 1
    · exact Or.inl (Or.inr ⟨ρ x, ⟨Nat.zero_le _, h1⟩, ρ.symm_apply_apply x⟩)
    · by_cases h2 : k < (ρ x).val ∧ (ρ x).val < n - 1
      · exact Or.inr ⟨ρ x, ⟨by omega, h2.2⟩, ρ.symm_apply_apply x⟩
      · left; left; have hc : (ρ x).val = n - 1 ∨ (ρ x).val = k - 1 ∨ (ρ x).val = k := by omega
        rcases hc with h | h | h
        · left; exact (ρ.symm_apply_eq.mpr (Fin.ext h.symm)).symm
        · right; left; exact (ρ.symm_apply_eq.mpr (Fin.ext h.symm)).symm
        · right; right; exact (ρ.symm_apply_eq.mpr (Fin.ext h.symm)).symm
  · intro S hS
    have hT₀Q : T₀.diagonalQuadruples = T.diagonalQuadruples.image (Finset.image ρ) := by
      rw [rotate_iterate_quadruples]; exact Finset.image_congr fun A _ ↦
        Finset.image_congr fun x _ ↦ (edgeRotateEquiv_pow_apply r x).symm
    obtain ⟨d, hdT, hdS⟩ := mem_diagonalQuadruples_iff.mp
      (hT₀Q ▸ Finset.mem_image_of_mem _ hS)
    have hncL := T₀.not_crosses_of_mem hdL hdT; have hncR := T₀.not_crosses_of_mem hdR hdT
    rw [PolygonDiagonal.crosses_iff] at hncL hncR; dsimp only at hncL hncR
    have hd1 := d.lo_add_one_lt_hi; have := d.hi.isLt; have hd3 := d.not_wrap
    by_cases hhi : d.hi.val ≤ k
    · left; intro x hx; rw [hmem_X]
      have hx' := hdS ▸ Finset.mem_image_of_mem ρ hx
      rw [PolygonDiagonal.mem_incidentEdges_iff] at hx'
      simp only [Fin.ext_iff, PolygonDiagonal.prevEdge_val] at hx'; split_ifs at hx' <;> omega
    · right; intro x hx; rw [hmem_Y]
      have hx' := hdS ▸ Finset.mem_image_of_mem ρ hx
      rw [PolygonDiagonal.mem_incidentEdges_iff] at hx'
      simp only [Fin.ext_iff, PolygonDiagonal.prevEdge_val] at hx'; split_ifs at hx' <;> omega

/-! ### Ternary Decomposition around an Internal Triangle -/

private lemma noncrossing_pair_cases {a b c u v : ℕ} (huv : u < v)
    (h1 : ¬ (a < u ∧ u < b ∧ b < v ∨ u < a ∧ a < v ∧ v < b))
    (h2 : ¬ (b < u ∧ u < c ∧ c < v ∨ u < b ∧ b < v ∧ v < c))
    (h3 : ¬ (a < u ∧ u < c ∧ c < v ∨ u < a ∧ a < v ∧ v < c)) :
    (a ≤ u ∧ v ≤ b) ∨ (b ≤ u ∧ v ≤ c) ∨ ((u ≤ a ∨ c ≤ u) ∧ (v ≤ a ∨ c ≤ v)) := by
  omega

private lemma noncrossing_tri_partition {a b c v0 v1 v2 : ℕ}
    (hab : a < b) (hbc : b < c) (h01 : v0 < v1) (h12 : v1 < v2)
    (hne : ¬ (v0 = a ∧ v1 = b ∧ v2 = c))
    (c01 : (a ≤ v0 ∧ v1 ≤ b) ∨ (b ≤ v0 ∧ v1 ≤ c) ∨ ((v0 ≤ a ∨ c ≤ v0) ∧ (v1 ≤ a ∨ c ≤ v1)))
    (c12 : (a ≤ v1 ∧ v2 ≤ b) ∨ (b ≤ v1 ∧ v2 ≤ c) ∨ ((v1 ≤ a ∨ c ≤ v1) ∧ (v2 ≤ a ∨ c ≤ v2)))
    (c02 : (a ≤ v0 ∧ v2 ≤ b) ∨ (b ≤ v0 ∧ v2 ≤ c) ∨ ((v0 ≤ a ∨ c ≤ v0) ∧ (v2 ≤ a ∨ c ≤ v2))) :
    (a ≤ v0 ∧ v2 ≤ b) ∨ (b ≤ v0 ∧ v2 ≤ c) ∨
      ((v0 ≤ a ∨ c ≤ v0) ∧ (v1 ≤ a ∨ c ≤ v1) ∧ (v2 ≤ a ∨ c ≤ v2)) := by
  rcases c02 with h | h | ⟨h0, h2⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨h0, by
      rcases c01 with c1 | c1 | c1 <;> rcases c12 with c2 | c2 | c2 <;> omega, h2⟩)

/-- Ternary decomposition around an internal triangle: any triangulation `T` of a convex `n`-gon
with `0 < T.internalTriangleCount` contains an internal triangle whose three diagonal sides yield
pairwise distinct boundary edges `i₁, ..., i₆` and disjoint edge sets `X, Y, Z` partitioning
`Fin n \ {i₁, ..., i₆}`, together with three strictly smaller triangulations `T_X, T_Y, T_Z`
preserving incident quadruples and satisfying `T.internalTriangleCount =
T_X.internalTriangleCount + T_Y.internalTriangleCount + T_Z.internalTriangleCount + 1`. -/
theorem exists_internal_ternary_decomp {n : ℕ} (T : PolygonTriangulation n)
    (hI : 0 < T.internalTriangleCount) :
    ∃ (i₁ i₂ i₃ i₄ i₅ i₆ : Fin n) (X Y Z : Finset (Fin n)),
      let S₀ : Finset (Fin n) := {i₁, i₂, i₃, i₄, i₅, i₆}
      let S₁ : Finset (Fin n) := {i₁, i₂, i₃, i₄}
      let S₂ : Finset (Fin n) := {i₃, i₄, i₅, i₆}
      let S₃ : Finset (Fin n) := {i₁, i₂, i₅, i₆}
      [i₁, i₂, i₃, i₄, i₅, i₆].Nodup ∧
      Disjoint S₀ X ∧ Disjoint S₀ Y ∧ Disjoint S₀ Z ∧
      Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z ∧
      S₀ ∪ X ∪ Y ∪ Z = Finset.univ ∧
      S₁ ∈ T.diagonalQuadruples ∧ S₂ ∈ T.diagonalQuadruples ∧ S₃ ∈ T.diagonalQuadruples ∧
      X.card + 4 < n ∧ Y.card + 4 < n ∧ Z.card + 4 < n ∧
      (∀ S ∈ T.diagonalQuadruples, S ⊆ X ∪ S₁ ∨ S ⊆ Y ∪ S₂ ∨ S ⊆ Z ∪ S₃) ∧
      ∃ (T_X : PolygonTriangulation (X.card + 4))
        (T_Y : PolygonTriangulation (Y.card + 4))
        (T_Z : PolygonTriangulation (Z.card + 4))
        (e_X : Fin (X.card + 4) ≃ (X ∪ S₁ : Finset (Fin n)))
        (e_Y : Fin (Y.card + 4) ≃ (Y ∪ S₂ : Finset (Fin n)))
        (e_Z : Fin (Z.card + 4) ≃ (Z ∪ S₃ : Finset (Fin n))),
        T.internalTriangleCount =
          T_X.internalTriangleCount + T_Y.internalTriangleCount + T_Z.internalTriangleCount + 1 ∧
        (T.diagonalQuadruples.filter (· ⊆ X ∪ S₁)).card = X.card + 1 ∧
        (T.diagonalQuadruples.filter (· ⊆ Y ∪ S₂)).card = Y.card + 1 ∧
        (T.diagonalQuadruples.filter (· ⊆ Z ∪ S₃)).card = Z.card + 1 ∧
        T.diagonalQuadruples.filter (· ⊆ X ∪ S₁) =
          T_X.diagonalQuadruples.image (fun A ↦ A.image (fun j ↦ (e_X j : Fin n))) ∧
        T.diagonalQuadruples.filter (· ⊆ Y ∪ S₂) =
          T_Y.diagonalQuadruples.image (fun A ↦ A.image (fun j ↦ (e_Y j : Fin n))) ∧
        T.diagonalQuadruples.filter (· ⊆ Z ∪ S₃) =
          T_Z.diagonalQuadruples.image (fun A ↦ A.image (fun j ↦ (e_Z j : Fin n))) := by
  have hI' : 0 < T.internalTriangles.card := by rwa [← internalTriangleCount_def]
  obtain ⟨Δ, hΔ⟩ := Finset.card_pos.mp hI'
  obtain ⟨hΔT, hΔI⟩ := mem_internalTriangles_iff.mp hΔ
  rw [mem_triangles_iff] at hΔT
  have hn6 : 6 ≤ n := Δ.six_le_of_isInternal hΔI
  have ⟨hab, hbc, hnot⟩ := PolygonTriangle.isInternal_iff.mp hΔI
  have ha_lt : Δ.v0.val < n := Δ.v0.isLt; have hb_lt : Δ.v1.val < n := Δ.v1.isLt
  have hc : Δ.v2.val < n := Δ.v2.isLt
  set a := Δ.v0.val; set b := Δ.v1.val; set c := Δ.v2.val
  have : Δ.v0.val + 1 < Δ.v1.val := hab; have : Δ.v1.val + 1 < Δ.v2.val := hbc
  have hnot' : ¬ (Δ.v0.val = 0 ∧ Δ.v2.val + 1 = n) := hnot
  let i₁ := PolygonDiagonal.prevEdge Δ.v0; let i₂ := Δ.v0
  let i₃ := PolygonDiagonal.prevEdge Δ.v1; let i₄ := Δ.v1
  let i₅ := PolygonDiagonal.prevEdge Δ.v2; let i₆ := Δ.v2
  let X : Finset (Fin n) := Finset.univ.filter fun e : Fin n ↦ a + 1 ≤ e.val ∧ e.val < b - 1
  let Y : Finset (Fin n) := Finset.univ.filter fun e : Fin n ↦ b + 1 ≤ e.val ∧ e.val < c - 1
  let Z : Finset (Fin n) := Finset.univ.filter fun e : Fin n ↦
    if a = 0 then c < e.val ∧ e.val < n - 1 else c < e.val ∨ e.val < a - 1
  let S₀ : Finset (Fin n) := {i₁, i₂, i₃, i₄, i₅, i₆}
  let S₁ : Finset (Fin n) := {i₁, i₂, i₃, i₄}
  let S₂ : Finset (Fin n) := {i₃, i₄, i₅, i₆}
  let S₃ : Finset (Fin n) := {i₁, i₂, i₅, i₆}
  have hnd : [i₁, i₂, i₃, i₄, i₅, i₆].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true, Fin.ext_iff, PolygonDiagonal.prevEdge_val,
      i₁, i₂, i₃, i₄, i₅, i₆]
    repeat' constructor
    all_goals try split_ifs
    all_goals omega
  have hS₀card : S₀.card = 6 := by
    have h1 := List.toFinset_card_of_nodup hnd; simpa [S₀] using h1
  have hSX : Disjoint S₀ X := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
      PolygonDiagonal.prevEdge_val, i₁, i₂, i₃, i₄, i₅, i₆] at h1
    have h2' := (Finset.mem_filter.mp h2).2; dsimp only [a, b] at h2'
    rcases h1 with h | h | h | h | h | h <;> (try split_ifs at h) <;> omega
  have hSY : Disjoint S₀ Y := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
      PolygonDiagonal.prevEdge_val, i₁, i₂, i₃, i₄, i₅, i₆] at h1
    have h2' := (Finset.mem_filter.mp h2).2; dsimp only [b, c] at h2'
    rcases h1 with h | h | h | h | h | h <;> (try split_ifs at h) <;> omega
  have hSZ : Disjoint S₀ Z := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
      PolygonDiagonal.prevEdge_val, i₁, i₂, i₃, i₄, i₅, i₆] at h1
    have h2' := (Finset.mem_filter.mp h2).2; dsimp only [a, c] at h2'
    rcases h1 with h | h | h | h | h | h <;> (try split_ifs at h) <;> split_ifs at h2' <;> omega
  have hXY : Disjoint X Y := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hXZ : Disjoint X Z := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2
    split_ifs at * <;> omega
  have hYZ : Disjoint Y Z := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2
    split_ifs at * <;> omega
  have huniv : S₀ ∪ X ∪ Y ∪ Z = Finset.univ := by
    ext e; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true, S₀, X, Y, Z, Fin.ext_iff,
      PolygonDiagonal.prevEdge_val, i₁, i₂, i₃, i₄, i₅, i₆]
    have := e.isLt; split_ifs <;> omega
  have hXcard : X.card = b - a - 2 := by
    rw [card_filter_Ico (a + 1) (b - 1) (by omega) (by omega)]; omega
  have hYcard : Y.card = c - b - 2 := by
    rw [card_filter_Ico (b + 1) (c - 1) (by omega) (by omega)]; omega
  have hsum_card : S₀.card + X.card + Y.card + Z.card = n := by
    have h3 := congrArg Finset.card huniv
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hSZ, hXZ⟩, hYZ⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hSY, hXY⟩),
      Finset.card_union_of_disjoint hSX, Finset.card_univ, Fintype.card_fin] at h3
    exact h3
  have hZcard : Z.card = n - c + a - 2 := by omega
  let d01 := Δ.diag01 hΔI; let d12 := Δ.diag12 hΔI; let d02 := Δ.diag02 hΔI
  have hd01 : d01 ∈ T.diagonals := PolygonTriangle.diag01_mem hΔT hΔI
  have hd12 : d12 ∈ T.diagonals := PolygonTriangle.diag12_mem hΔT hΔI
  have hd02 : d02 ∈ T.diagonals := PolygonTriangle.diag02_mem hΔT hΔI
  have hS₁ : S₁ ∈ T.diagonalQuadruples := mem_diagonalQuadruples_iff.mpr ⟨d01, hd01, by
    rw [PolygonDiagonal.incidentEdges_def]; dsimp only [S₁, i₁, i₂, i₃, i₄]; simp [d01]⟩
  have hS₂ : S₂ ∈ T.diagonalQuadruples := mem_diagonalQuadruples_iff.mpr ⟨d12, hd12, by
    rw [PolygonDiagonal.incidentEdges_def]; dsimp only [S₂, i₃, i₄, i₅, i₆]; simp [d12]⟩
  have hS₃ : S₃ ∈ T.diagonalQuadruples := mem_diagonalQuadruples_iff.mpr ⟨d02, hd02, by
    rw [PolygonDiagonal.incidentEdges_def]; dsimp only [S₃, i₁, i₂, i₅, i₆]; simp [d02]⟩
  let rX := n - a; let kX := b - a; let rY := n - b; let kY := c - b
  let rZ := n - c; let kZ := n - c + a
  let ρX : Fin n ≃ Fin n := (PolygonDiagonal.edgeRotateEquiv n) ^ rX
  let ρY : Fin n ≃ Fin n := (PolygonDiagonal.edgeRotateEquiv n) ^ rY
  let ρZ : Fin n ≃ Fin n := (PolygonDiagonal.edgeRotateEquiv n) ^ rZ
  have hρ_val : ∀ (v : ℕ) (_ : v < n) (e : Fin n),
      (((PolygonDiagonal.edgeRotateEquiv n ^ (n - v) : Equiv.Perm (Fin n)) e).val) =
        if v ≤ e.val then e.val - v else e.val + (n - v) := fun v hv e ↦ by
    rw [edgeRotateEquiv_pow_apply, edgeRotate_iterate_val]; exact add_sub_mod_eq hv e.isLt
  have hW_img : ∀ (W : Finset (Fin n)) (ρ : Fin n ≃ Fin n) (k : ℕ),
      (∀ e : Fin n, e ∈ W ↔ (ρ e).val ≤ k ∨ (ρ e).val = n - 1) →
      W = (Finset.univ.filter fun e : Fin n ↦ e.val ≤ k ∨ e.val = n - 1).image ρ.symm :=
    fun W ρ k hiff ↦ by
      ext e; rw [hiff, Finset.mem_image]
      exact ⟨fun h ↦ ⟨ρ e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, ρ.symm_apply_apply e⟩,
        fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx, ρ.apply_symm_apply]; exact (Finset.mem_filter.mp hy).2⟩
  have hWX := hW_img (X ∪ S₁) ρX kX fun e ↦ by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, X, S₁, Fin.ext_iff, PolygonDiagonal.prevEdge_val, i₁, i₂, i₃, i₄]
    rw [hρ_val a (by omega) e]; have he := e.isLt; split_ifs <;> omega
  have hWY := hW_img (Y ∪ S₂) ρY kY fun e ↦ by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Y, S₂, Fin.ext_iff, PolygonDiagonal.prevEdge_val, i₃, i₄, i₅, i₆]
    rw [hρ_val b (by omega) e]; have he := e.isLt; split_ifs <;> omega
  have hWZ := hW_img (Z ∪ S₃) ρZ kZ fun e ↦ by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Z, S₃, Fin.ext_iff, PolygonDiagonal.prevEdge_val, i₁, i₂, i₅, i₆]
    rw [hρ_val c (by omega) e]; have he := e.isLt; split_ifs <;> omega
  have hmod0 : ∀ v < n, (v + (n - v)) % n = 0 := fun v hv ↦ by
    rw [add_sub_mod_eq hv hv]; split_ifs <;> omega
  have hd_X : (⟨⟨0, by omega⟩, ⟨kX, by omega⟩, by dsimp only; omega,
      by dsimp only; omega⟩ : PolygonDiagonal n) ∈ (rotate^[rX] T).diagonals := by
    refine mem_rotate_iterate_of_endpoints hd01 ?_; ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, d01, PolygonTriangle.diag01_lo,
      PolygonTriangle.diag01_hi]
    rw [show (a + rX) % n = 0 from hmod0 a ha_lt,
      show (b + rX) % n = kX by
        change (b + (n - a)) % n = kX; rw [add_sub_mod_eq ha_lt hb_lt]; split_ifs <;> omega]
  have hd_Y : (⟨⟨0, by omega⟩, ⟨kY, by omega⟩, by dsimp only; omega,
      by dsimp only; omega⟩ : PolygonDiagonal n) ∈ (rotate^[rY] T).diagonals := by
    refine mem_rotate_iterate_of_endpoints hd12 ?_; ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, d12, PolygonTriangle.diag12_lo,
      PolygonTriangle.diag12_hi]
    rw [show (b + rY) % n = 0 from hmod0 b hb_lt,
      show (c + rY) % n = kY by
        change (c + (n - b)) % n = kY; rw [add_sub_mod_eq hb_lt hc]; split_ifs <;> omega]
  have hd_Z : (⟨⟨0, by omega⟩, ⟨kZ, by omega⟩, by dsimp only; omega,
      by dsimp only; omega⟩ : PolygonDiagonal n) ∈ (rotate^[rZ] T).diagonals := by
    refine mem_rotate_iterate_of_endpoints hd02 ?_; ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, d02, PolygonTriangle.diag02_lo,
      PolygonTriangle.diag02_hi]
    rw [show (a + rZ) % n = kZ by
        change (a + (n - c)) % n = kZ; rw [add_sub_mod_eq hc ha_lt]; split_ifs <;> omega,
      show (c + rZ) % n = 0 from hmod0 c hc, or_comm]
  obtain ⟨T_X, e_X, hIX, hQX, hCX⟩ :=
    leftCap_pulled_cast (m := X.card + 4) T rX kX (by omega) (by omega) hd_X (by omega) _ hWX
  obtain ⟨T_Y, e_Y, hIY, hQY, hCY⟩ :=
    leftCap_pulled_cast (m := Y.card + 4) T rY kY (by omega) (by omega) hd_Y (by omega) _ hWY
  obtain ⟨T_Z, e_Z, hIZ, hQZ, hCZ⟩ :=
    leftCap_pulled_cast (m := Z.card + 4) T rZ kZ (by omega) (by omega) hd_Z (by omega) _ hWZ
  have hsub_le : ∀ (u v : ℕ) {x : ℕ}, u < v → v < n → x < n →
      ((x + (n - u)) % n ≤ v - u ↔ u ≤ x ∧ x ≤ v) := fun u v x huv hvn hx ↦ by
    rw [add_sub_mod_eq (by omega) hx]; split_ifs <;> omega
  have hIX' : T_X.internalTriangleCount =
      (T.internalTriangles.filter fun Γ ↦ a ≤ Γ.v0.val ∧ Γ.v2.val ≤ b).card := by
    rw [hIX, card_filter_rotate_iterate_internalTriangles]; congr 1; ext Γ
    have : Γ.v0.val < Γ.v1.val := Γ.v0_lt_v1; have : Γ.v1.val < Γ.v2.val := Γ.v1_lt_v2
    simp only [Finset.mem_filter, rX, kX, hsub_le a b (by omega) (by omega) Γ.v0.isLt,
      hsub_le a b (by omega) (by omega) Γ.v1.isLt, hsub_le a b (by omega) (by omega) Γ.v2.isLt]
    exact ⟨fun ⟨hΓ, ⟨h1, _⟩, _, _, h2⟩ ↦ ⟨hΓ, h1, h2⟩,
      fun ⟨hΓ, h1, h2⟩ ↦ ⟨hΓ, ⟨h1, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, h2⟩⟩⟩
  have hIY' : T_Y.internalTriangleCount =
      (T.internalTriangles.filter fun Γ ↦ b ≤ Γ.v0.val ∧ Γ.v2.val ≤ c).card := by
    rw [hIY, card_filter_rotate_iterate_internalTriangles]; congr 1; ext Γ
    have : Γ.v0.val < Γ.v1.val := Γ.v0_lt_v1; have : Γ.v1.val < Γ.v2.val := Γ.v1_lt_v2
    simp only [Finset.mem_filter, rY, kY, hsub_le b c (by omega) (by omega) Γ.v0.isLt,
      hsub_le b c (by omega) (by omega) Γ.v1.isLt, hsub_le b c (by omega) (by omega) Γ.v2.isLt]
    exact ⟨fun ⟨hΓ, ⟨h1, _⟩, _, _, h2⟩ ↦ ⟨hΓ, h1, h2⟩,
      fun ⟨hΓ, h1, h2⟩ ↦ ⟨hΓ, ⟨h1, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, h2⟩⟩⟩
  have hIZ' : T_Z.internalTriangleCount =
      (T.internalTriangles.filter fun Γ ↦ (Γ.v0.val ≤ a ∨ c ≤ Γ.v0.val) ∧
        (Γ.v1.val ≤ a ∨ c ≤ Γ.v1.val) ∧ (Γ.v2.val ≤ a ∨ c ≤ Γ.v2.val)).card := by
    rw [hIZ, card_filter_rotate_iterate_internalTriangles]; congr 1; ext Γ
    have hZle : ∀ x : ℕ, x < n → ((x + (n - c)) % n ≤ n - c + a ↔ x ≤ a ∨ c ≤ x) := fun x hx ↦ by
      rw [add_sub_mod_eq (by omega) hx]; split_ifs <;> omega
    simp only [Finset.mem_filter, rZ, kZ, hZle _ Γ.v0.isLt, hZle _ Γ.v1.isLt, hZle _ Γ.v2.isLt]
  let FX := T.internalTriangles.filter fun Γ ↦ a ≤ Γ.v0.val ∧ Γ.v2.val ≤ b
  let FY := T.internalTriangles.filter fun Γ ↦ b ≤ Γ.v0.val ∧ Γ.v2.val ≤ c
  let FZ := T.internalTriangles.filter fun Γ ↦ (Γ.v0.val ≤ a ∨ c ≤ Γ.v0.val) ∧
    (Γ.v1.val ≤ a ∨ c ≤ Γ.v1.val) ∧ (Γ.v2.val ≤ a ∨ c ≤ Γ.v2.val)
  have hside_diag : ∀ {u v : Fin n} (d' : PolygonDiagonal n), d' ∈ T.diagonals →
      d'.lo = u → d'.hi = v → u.val < v.val →
      (a ≤ u.val ∧ v.val ≤ b) ∨ (b ≤ u.val ∧ v.val ≤ c) ∨
        ((u.val ≤ a ∨ c ≤ u.val) ∧ (v.val ≤ a ∨ c ≤ v.val)) := by
    intro u v d' hd' hlo hhi huv
    have h1 := T.not_crosses_of_mem hd01 hd'; have h2 := T.not_crosses_of_mem hd12 hd'
    have h3 := T.not_crosses_of_mem hd02 hd'; rw [PolygonDiagonal.crosses_iff] at h1 h2 h3
    dsimp only [d01, d12, d02] at h1 h2 h3
    simp only [PolygonTriangle.diag01_lo, PolygonTriangle.diag01_hi, PolygonTriangle.diag12_lo,
      PolygonTriangle.diag12_hi, PolygonTriangle.diag02_lo, PolygonTriangle.diag02_hi,
      hlo, hhi] at h1 h2 h3
    exact noncrossing_pair_cases huv h1 h2 h3
  have hIeq : T.internalTriangleCount =
      T_X.internalTriangleCount + T_Y.internalTriangleCount + T_Z.internalTriangleCount + 1 := by
    have hdXY : Disjoint FX FY := Finset.disjoint_left.mpr fun Γ h1 h2 ↦ by
      have := Γ.v0_lt_v1; have := Γ.v1_lt_v2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hdXZ : Disjoint FX FZ := Finset.disjoint_left.mpr fun Γ h1 h2 ↦ by
      have := Γ.v0_lt_v1; have := Γ.v1_lt_v2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hdYZ : Disjoint FY FZ := Finset.disjoint_left.mpr fun Γ h1 h2 ↦ by
      have := Γ.v0_lt_v1; have := Γ.v1_lt_v2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hpart : T.internalTriangles.erase Δ = FX ∪ FY ∪ FZ := by
      ext Γ; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter, FX, FY, FZ]
      constructor
      · rintro ⟨hne, hΓI⟩
        obtain ⟨hΓT, hΓInt⟩ := mem_internalTriangles_iff.mp hΓI; rw [mem_triangles_iff] at hΓT
        rcases noncrossing_tri_partition (by omega) (by omega) Γ.v0_lt_v1 Γ.v1_lt_v2
            (fun ⟨h0, h1, h2⟩ ↦
              hne (PolygonTriangle.ext (Fin.ext h0) (Fin.ext h1) (Fin.ext h2)))
            (hside_diag (u := Γ.v0) (v := Γ.v1) _ (PolygonTriangle.diag01_mem hΓT hΓInt)
              (by simp) (by simp) Γ.v0_lt_v1)
            (hside_diag (u := Γ.v1) (v := Γ.v2) _ (PolygonTriangle.diag12_mem hΓT hΓInt)
              (by simp) (by simp) Γ.v1_lt_v2)
            (hside_diag (u := Γ.v0) (v := Γ.v2) _ (PolygonTriangle.diag02_mem hΓT hΓInt)
              (by simp) (by simp) (lt_trans Γ.v0_lt_v1 Γ.v1_lt_v2)) with h | h | h
        exacts [Or.inl (Or.inl ⟨hΓI, h⟩), Or.inl (Or.inr ⟨hΓI, h⟩), Or.inr ⟨hΓI, h⟩]
      · rintro ((⟨hΓI, h⟩ | ⟨hΓI, h⟩) | ⟨hΓI, h⟩) <;> refine ⟨fun hΔeq ↦ ?_, hΓI⟩ <;>
          have hv0 := congrArg (·.v0.val) hΔeq <;> have hv1 := congrArg (·.v1.val) hΔeq <;>
          have hv2 := congrArg (·.v2.val) hΔeq <;> dsimp only [a, b, c] at h <;> omega
    have hcard := congrArg Finset.card hpart
    rw [Finset.card_erase_of_mem hΔ, Finset.card_union_of_disjoint
      (Finset.disjoint_union_left.mpr ⟨hdXZ, hdYZ⟩), Finset.card_union_of_disjoint hdXY] at hcard
    dsimp only [FX, FY, FZ] at hcard; have := Finset.card_pos.mpr ⟨Δ, hΔ⟩
    rw [internalTriangleCount_def, hIX', hIY', hIZ']; omega
  refine ⟨i₁, i₂, i₃, i₄, i₅, i₆, X, Y, Z,
    hnd, hSX, hSY, hSZ, hXY, hXZ, hYZ, huniv, hS₁, hS₂, hS₃,
    by omega, by omega, by omega, ?_, T_X, T_Y, T_Z, e_X, e_Y, e_Z, hIeq,
    (by dsimp only [S₁, kX] at hCX; omega), (by dsimp only [S₂, kY] at hCY; omega),
    (by dsimp only [S₃, kZ] at hCZ; omega), hQX, hQY, hQZ⟩
  intro S hS; obtain ⟨d, hdT, rfl⟩ := mem_diagonalQuadruples_iff.mp hS
  have hd1 := d.lo_add_one_lt_hi; have := d.hi.isLt; have := d.not_wrap
  rcases hside_diag d hdT rfl rfl (by omega) with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
  · left; intro e he; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, X, Fin.ext_iff,
      PolygonDiagonal.mem_incidentEdges_iff, PolygonDiagonal.prevEdge_val, i₁, i₂, i₃, i₄] at he ⊢
    dsimp only [a, b] at he hlo hhi ⊢
    rcases he with h | h | h | h <;> (try split_ifs at h) <;> split_ifs <;> omega
  · right; left; intro e he; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_insert, Finset.mem_singleton, Y, Fin.ext_iff,
      PolygonDiagonal.mem_incidentEdges_iff, PolygonDiagonal.prevEdge_val, i₃, i₄, i₅, i₆] at he ⊢
    dsimp only [b, c] at he hlo hhi ⊢
    rcases he with h | h | h | h <;> (try split_ifs at h) <;> split_ifs <;> omega
  · right; right; intro e he; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_insert, Finset.mem_singleton, Z, Fin.ext_iff,
      PolygonDiagonal.mem_incidentEdges_iff, PolygonDiagonal.prevEdge_val, i₁, i₂, i₅, i₆] at he ⊢
    dsimp only [a, c] at he hlo hhi ⊢
    rcases he with h | h | h | h <;> (try split_ifs at h) <;> split_ifs <;> omega

/-! ### Inscribed Half-Gon Extremal Witness (`I(T) = ⌊n/2⌋ - 2`) -/

private def halfGonEarFun (n : ℕ) (hn : 6 ≤ n) (k : Fin (n / 2 - 1)) : PolygonDiagonal n :=
  ⟨⟨2 * k.val, by have := k.isLt; omega⟩, ⟨2 * k.val + 2, by have := k.isLt; omega⟩,
   by simp only; omega, by have := k.isLt; simp only; omega⟩

private lemma halfGonEarFun_inj (n : ℕ) (hn : 6 ≤ n) :
    Function.Injective (halfGonEarFun n hn) := fun _ _ h ↦
  Fin.ext (by have hlo := congrArg (·.lo.val) h; dsimp only [halfGonEarFun] at hlo; omega)

private def halfGonChordFun (n : ℕ) (hn : 6 ≤ n) (k : Fin (n / 2 - 2)) : PolygonDiagonal n :=
  ⟨⟨0, by omega⟩, ⟨2 * (k.val + 2), by have := k.isLt; omega⟩,
   by simp only; omega, by have := k.isLt; simp only; omega⟩

private lemma halfGonChordFun_inj (n : ℕ) (hn : 6 ≤ n) :
    Function.Injective (halfGonChordFun n hn) := fun _ _ h ↦
  Fin.ext (by have hhi := congrArg (·.hi.val) h; dsimp only [halfGonChordFun] at hhi; omega)

private def halfGonWrap (n : ℕ) (hn : 6 ≤ n) : Finset (PolygonDiagonal n) :=
  if n % 2 = 1 then
    {⟨⟨0, by omega⟩, ⟨n - 2, by omega⟩, by simp only; omega, by simp only; omega⟩} else ∅

private def halfGonDiags (n : ℕ) (hn : 6 ≤ n) : Finset (PolygonDiagonal n) :=
  Finset.univ.image (halfGonEarFun n hn) ∪
  Finset.univ.image (halfGonChordFun n hn) ∪ halfGonWrap n hn

private lemma halfGonDiags_isNClique (n : ℕ) (hn : 6 ≤ n) :
    (polygonDiagonalGraph n).IsNClique (n - 3) (halfGonDiags n hn) := by
  let E := Finset.univ.image (halfGonEarFun n hn)
  let C := Finset.univ.image (halfGonChordFun n hn)
  let W := halfGonWrap n hn
  have hW_mem : ∀ w ∈ W, n % 2 = 1 ∧ w.lo.val = 0 ∧ w.hi.val = n - 2 := fun w hw ↦ by
    dsimp only [W, halfGonWrap] at hw; split_ifs at hw with hodd
    · rw [Finset.mem_singleton.mp hw]; exact ⟨hodd, rfl, rfl⟩
    · exact absurd hw (Finset.notMem_empty _)
  have hEC : Disjoint E C := Finset.disjoint_left.mpr fun d h1 h2 ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨k, _, heq⟩ := Finset.mem_image.mp h2
    have h1 := congrArg (·.lo.val) heq; have h2 := congrArg (·.hi.val) heq
    dsimp only [halfGonEarFun, halfGonChordFun] at h1 h2; omega
  have hEW : Disjoint E W := Finset.disjoint_left.mpr fun d h1 h2 ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨hodd, _, hhi⟩ := hW_mem _ h2
    have := j.isLt; dsimp only [halfGonEarFun] at hhi; omega
  have hCW : Disjoint C W := Finset.disjoint_left.mpr fun d h1 h2 ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨hodd, _, hhi⟩ := hW_mem _ h2
    have := k.isLt; dsimp only [halfGonChordFun] at hhi; omega
  have hcl : (polygonDiagonalGraph n).IsClique (halfGonDiags n hn : Set _) := by
    intro x hx y hy hxy; refine ⟨hxy, ?_⟩
    simp only [halfGonDiags, Finset.mem_coe, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and] at hx hy
    rw [PolygonDiagonal.crosses_iff]
    rcases hx with (⟨j₁, rfl⟩ | ⟨k₁, rfl⟩) | hxW <;> rcases hy with (⟨j₂, rfl⟩ | ⟨k₂, rfl⟩) | hyW
    · dsimp only [halfGonEarFun]; omega
    · dsimp only [halfGonEarFun, halfGonChordFun]; omega
    · obtain ⟨_, hlo, hhi⟩ := hW_mem _ hyW; have := j₁.isLt; dsimp only [halfGonEarFun]; omega
    · dsimp only [halfGonEarFun, halfGonChordFun]; omega
    · dsimp only [halfGonChordFun]; omega
    · obtain ⟨_, hlo, _⟩ := hW_mem _ hyW; have := k₁.isLt; dsimp only [halfGonChordFun]; omega
    · obtain ⟨_, hlo, hhi⟩ := hW_mem _ hxW; have := j₂.isLt; dsimp only [halfGonEarFun]; omega
    · obtain ⟨_, hlo, _⟩ := hW_mem _ hxW; have := k₂.isLt; dsimp only [halfGonChordFun]; omega
    · obtain ⟨_, _, _⟩ := hW_mem _ hxW; obtain ⟨_, _, _⟩ := hW_mem _ hyW; omega
  refine ⟨hcl, show (E ∪ C ∪ W).card = n - 3 by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hEW, hCW⟩),
      Finset.card_union_of_disjoint hEC,
      Finset.card_image_of_injective _ (halfGonEarFun_inj n hn),
      Finset.card_image_of_injective _ (halfGonChordFun_inj n hn),
      Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    dsimp only [W, halfGonWrap]; split_ifs <;>
      simp only [Finset.card_empty, Finset.card_singleton] <;> omega⟩

end PolygonTriangulation
end

public section
namespace PolygonTriangulation

/-- Explicit triangulation of a convex `n`-gon (`4 ≤ n`) realizing `n / 2 - 2` internal
triangles: a fan triangulation for `n ≤ 5`, and an inscribed `(n / 2)`-gon with `n / 2 - 1` ears,
fan chords `(0, 2k)`, and an extra ear `(0, n - 2)` when `n` is odd for `6 ≤ n`. -/
def inscribedHalfGon (n : ℕ) (hn : 4 ≤ n) : PolygonTriangulation n :=
  if hn5 : n ≤ 5 then fan n ⟨0, by omega⟩
  else ⟨halfGonDiags n (by omega), halfGonDiags_isNClique n (by omega)⟩

private def halfGonEarTriFun (n : ℕ) (_ : 6 ≤ n) (k : Fin (n / 2 - 1)) : PolygonTriangle n :=
  ⟨⟨2 * k.val, by have := k.isLt; omega⟩, ⟨2 * k.val + 1, by have := k.isLt; omega⟩,
   ⟨2 * k.val + 2, by have := k.isLt; omega⟩,
   Fin.lt_def.mpr (by dsimp only; omega), Fin.lt_def.mpr (by dsimp only; omega)⟩

private lemma halfGonEarTriFun_inj (n : ℕ) (hn : 6 ≤ n) :
    Function.Injective (halfGonEarTriFun n hn) := fun _ _ h ↦
  Fin.ext (by have hv0 := congrArg (·.v0.val) h; dsimp only [halfGonEarTriFun] at hv0; omega)

private def halfGonIntTriFun (n : ℕ) (hn : 6 ≤ n) (k : Fin (n / 2 - 2)) : PolygonTriangle n :=
  ⟨⟨0, by omega⟩, ⟨2 * k.val + 2, by have := k.isLt; omega⟩,
   ⟨2 * k.val + 4, by have := k.isLt; omega⟩,
   Fin.lt_def.mpr (by dsimp only; omega), Fin.lt_def.mpr (by dsimp only; omega)⟩

private lemma halfGonIntTriFun_inj (n : ℕ) (hn : 6 ≤ n) :
    Function.Injective (halfGonIntTriFun n hn) := fun _ _ h ↦
  Fin.ext (by have hv1 := congrArg (·.v1.val) h; dsimp only [halfGonIntTriFun] at hv1; omega)

private def halfGonWrapTris (n : ℕ) (_ : 6 ≤ n) : Finset (PolygonTriangle n) :=
  if n % 2 = 1 then
    {⟨⟨0, by omega⟩, ⟨n - 3, by omega⟩, ⟨n - 2, by omega⟩,
      Fin.lt_def.mpr (by dsimp only; omega), Fin.lt_def.mpr (by dsimp only; omega)⟩,
     ⟨⟨0, by omega⟩, ⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩,
      Fin.lt_def.mpr (by dsimp only; omega), Fin.lt_def.mpr (by dsimp only; omega)⟩}
  else
    {⟨⟨0, by omega⟩, ⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩,
      Fin.lt_def.mpr (by dsimp only; omega), Fin.lt_def.mpr (by dsimp only; omega)⟩}

/-- The `inscribedHalfGon` triangulation on `n ≥ 4` vertices has exactly `n / 2 - 2` internal
triangles. -/
theorem internalTriangleCount_inscribedHalfGon (n : ℕ) (hn : 4 ≤ n) :
    (inscribedHalfGon n hn).internalTriangleCount = n / 2 - 2 := by
  by_cases hn5 : n ≤ 5
  · rw [show inscribedHalfGon n hn = fan n ⟨0, by omega⟩ by
      simp only [inscribedHalfGon, hn5, ↓reduceDIte], internalTriangleCount_fan]; omega
  · have hn6 : 6 ≤ n := by omega
    rw [show inscribedHalfGon n hn = ⟨halfGonDiags n hn6, halfGonDiags_isNClique n hn6⟩ by
      simp only [inscribedHalfGon, hn5, ↓reduceDIte]]
    set T : PolygonTriangulation n := ⟨halfGonDiags n hn6, halfGonDiags_isNClique n hn6⟩
    let TE := Finset.univ.image (halfGonEarTriFun n hn6)
    let TI := Finset.univ.image (halfGonIntTriFun n hn6)
    let TW := halfGonWrapTris n hn6
    have hEar_mem : ∀ k : Fin (n / 2 - 1), halfGonEarFun n hn6 k ∈ T.diagonals := fun k ↦
      Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    have hChord_mem : ∀ k : Fin (n / 2 - 2), halfGonChordFun n hn6 k ∈ T.diagonals := fun k ↦
      Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    have hTE_mem : ∀ Δ ∈ TE, Δ.Mem T := fun Δ hΔ ↦ by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hΔ
      rw [PolygonTriangle.mem_iff, PolygonTriangle.isSide_iff, PolygonTriangle.isSide_iff,
        PolygonTriangle.isSide_iff]
      exact ⟨Or.inl rfl, Or.inl rfl, Or.inr (Or.inr ⟨halfGonEarFun n hn6 k, hEar_mem k, rfl, rfl⟩)⟩
    have hTI_mem : ∀ Δ ∈ TI, Δ.Mem T := fun Δ hΔ ↦ by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hΔ; have hk := k.isLt
      rw [PolygonTriangle.mem_iff, PolygonTriangle.isSide_iff, PolygonTriangle.isSide_iff,
        PolygonTriangle.isSide_iff]
      refine ⟨?_, ?_, Or.inr (Or.inr ⟨halfGonChordFun n hn6 k, hChord_mem k, rfl, rfl⟩)⟩
      · by_cases hk0 : k.val = 0
        · exact Or.inr (Or.inr ⟨halfGonEarFun n hn6 ⟨0, by omega⟩, hEar_mem _,
            by ext; rfl, by ext; dsimp only [halfGonEarFun, halfGonIntTriFun]; omega⟩)
        · exact Or.inr (Or.inr ⟨halfGonChordFun n hn6 ⟨k.val - 1, by omega⟩, hChord_mem _,
            by ext; rfl, by ext; dsimp only [halfGonChordFun, halfGonIntTriFun]; omega⟩)
      · exact Or.inr (Or.inr ⟨halfGonEarFun n hn6 ⟨k.val + 1, by omega⟩, hEar_mem _,
          by ext; dsimp only [halfGonEarFun, halfGonIntTriFun]; omega,
          by ext; dsimp only [halfGonEarFun, halfGonIntTriFun]; omega⟩)
    have hTW_mem : ∀ Δ ∈ TW, Δ.Mem T := fun Δ hΔ ↦ by
      dsimp only [TW, halfGonWrapTris] at hΔ; split_ifs at hΔ with hodd
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hΔ
        rcases hΔ with rfl | rfl
        · rw [PolygonTriangle.mem_iff, PolygonTriangle.isSide_iff, PolygonTriangle.isSide_iff,
            PolygonTriangle.isSide_iff]
          refine ⟨Or.inr (Or.inr ⟨halfGonChordFun n hn6 ⟨n / 2 - 3, by omega⟩, hChord_mem _,
              by ext; rfl, by ext; dsimp only [halfGonChordFun]; omega⟩),
            Or.inl (by dsimp only; omega),
            Or.inr (Or.inr ⟨⟨⟨0, by omega⟩, ⟨n - 2, by omega⟩, by simp only; omega,
              by simp only; omega⟩, Finset.mem_union_right _ (by
                simp only [halfGonWrap, hodd, reduceIte, Finset.mem_singleton]), rfl, rfl⟩)⟩
        · rw [PolygonTriangle.mem_iff, PolygonTriangle.isSide_iff, PolygonTriangle.isSide_iff,
            PolygonTriangle.isSide_iff]
          refine ⟨Or.inr (Or.inr ⟨⟨⟨0, by omega⟩, ⟨n - 2, by omega⟩, by simp only; omega,
              by simp only; omega⟩, Finset.mem_union_right _ (by
                simp only [halfGonWrap, hodd, reduceIte, Finset.mem_singleton]), rfl, rfl⟩),
            Or.inl (by dsimp only; omega), Or.inr (Or.inl ⟨rfl, by dsimp only; omega⟩)⟩
      · rw [Finset.mem_singleton.mp hΔ, PolygonTriangle.mem_iff, PolygonTriangle.isSide_iff,
          PolygonTriangle.isSide_iff, PolygonTriangle.isSide_iff]
        exact ⟨Or.inr (Or.inr ⟨halfGonChordFun n hn6 ⟨n / 2 - 3, by omega⟩, hChord_mem _,
            by ext; rfl, by ext; dsimp only [halfGonChordFun]; omega⟩),
          Or.inl (by dsimp only; omega), Or.inr (Or.inl ⟨rfl, by dsimp only; omega⟩)⟩
    have hEI : Disjoint TE TI := Finset.disjoint_left.mpr fun Δ h1 h2 ↦ by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨k, _, heq⟩ := Finset.mem_image.mp h2
      have hv0 := congrArg (·.v0.val) heq; have hv1 := congrArg (·.v1.val) heq
      dsimp only [halfGonEarTriFun, halfGonIntTriFun] at hv0 hv1; omega
    have hTW_prop : ∀ Δ ∈ TW,
        Δ.v0.val = 0 ∧ (n % 2 = 1 ∧ Δ.v2.val = n - 2 ∨ Δ.v2.val = n - 1) := fun Δ hΔ ↦ by
      dsimp only [TW, halfGonWrapTris] at hΔ; split_ifs at hΔ with hodd
      · rcases Finset.mem_insert.mp hΔ with rfl | h
        · exact ⟨rfl, Or.inl ⟨hodd, rfl⟩⟩
        · rw [Finset.mem_singleton.mp h]; exact ⟨rfl, Or.inr rfl⟩
      · rw [Finset.mem_singleton.mp hΔ]; exact ⟨rfl, Or.inr rfl⟩
    have hEW : Disjoint TE TW := Finset.disjoint_left.mpr fun Δ h1 h2 ↦ by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨h0, h2'⟩ := hTW_prop _ h2
      dsimp only [halfGonEarTriFun] at h0 h2'; omega
    have hIW : Disjoint TI TW := Finset.disjoint_left.mpr fun Δ h1 h2 ↦ by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, h2'⟩ := hTW_prop _ h2
      have := k.isLt; dsimp only [halfGonIntTriFun] at h2'; omega
    have hTW_card : TW.card = if n % 2 = 1 then 2 else 1 := by
      dsimp only [TW, halfGonWrapTris]; split_ifs
      · exact Finset.card_pair fun h ↦ by have := congrArg (·.v2.val) h; dsimp only at this; omega
      · exact Finset.card_singleton _
    have hcard_union : (TE ∪ TI ∪ TW).card = n - 2 := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hEW, hIW⟩),
        Finset.card_union_of_disjoint hEI,
        Finset.card_image_of_injective _ (halfGonEarTriFun_inj n hn6),
        Finset.card_image_of_injective _ (halfGonIntTriFun_inj n hn6),
        Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin, hTW_card]
      split_ifs <;> omega
    have htri_eq : T.triangles = TE ∪ TI ∪ TW :=
      (Finset.eq_of_subset_of_card_le (fun Δ hΔ ↦ by
        rw [mem_triangles_iff]; simp only [Finset.mem_union] at hΔ
        rcases hΔ with (h | h) | h; exacts [hTE_mem Δ h, hTI_mem Δ h, hTW_mem Δ h])
        (by rw [T.card_triangles (by omega), hcard_union])).symm
    have hInt_eq : T.internalTriangles = TI := by
      ext Δ; simp only [mem_internalTriangles_iff, htri_eq, Finset.mem_union]
      constructor
      · rintro ⟨(h | h) | h, hI⟩
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
          rw [PolygonTriangle.isInternal_iff] at hI; dsimp only [halfGonEarTriFun] at hI; omega
        · exact h
        · dsimp only [TW, halfGonWrapTris] at h; rw [PolygonTriangle.isInternal_iff] at hI
          split_ifs at h <;> simp only [Finset.mem_insert, Finset.mem_singleton] at h
          · rcases h with rfl | rfl <;> dsimp only at hI <;> omega
          · rw [h] at hI; dsimp only at hI; omega
      · intro h; refine ⟨Or.inl (Or.inr h), ?_⟩
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h; have := k.isLt
        rw [PolygonTriangle.isInternal_iff]; dsimp only [halfGonIntTriFun]; omega
    rw [internalTriangleCount_def, hInt_eq,
      Finset.card_image_of_injective _ (halfGonIntTriFun_inj n hn6),
      Finset.card_univ, Fintype.card_fin]

end PolygonTriangulation
end

end PaperLib
