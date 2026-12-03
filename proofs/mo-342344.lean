import OMAStatements.S_mo_342344

-- Problem: Infinitely many primes divide the floors ⌊rⁿ⌋ for non-integer r > 1
-- Source: https://mathoverflow.net/questions/342344
-- Upstream: statements/mo-342344.lean (declaration OMA.S_mo_342344.main)
-- Credit: @pauljones0

namespace OMA.P_mo_342344

open scoped BigOperators

section Helpers

lemma abs_prod_le_pow {ι : Type*} (S : Finset ι) (h : ι → ℤ) (B : ℤ) (hB : 0 ≤ B)
    (hbd : ∀ c ∈ S, |h c| ≤ B) : |∏ c ∈ S, h c| ≤ B ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S' ha ih =>
    rw [Finset.prod_insert ha, abs_mul, Finset.card_insert_of_notMem ha, pow_succ']
    have ha_bd : |h a| ≤ B := hbd a (Finset.mem_insert_self a S')
    have hS_bd : |∏ c ∈ S', h c| ≤ B ^ S'.card :=
      ih fun c hc => hbd c (Finset.mem_insert_of_mem hc)
    exact mul_le_mul ha_bd hS_bd (abs_nonneg _) hB

lemma abs_log_sub_log_ge {a b : ℕ} (hb : 1 ≤ b) (hba : b < a) :
    (a : ℝ)⁻¹ ≤ Real.log (a : ℝ) - Real.log (b : ℝ) := by
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hle := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
  rw [Real.log_div hb0.ne' ha0.ne'] at hle
  have hbaR : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hba
  have h1 : (b : ℝ) / (a : ℝ) - 1 ≤ -(1 / (a : ℝ)) := by
    have heq : (b : ℝ) / (a : ℝ) - 1 = -(((a : ℝ) - (b : ℝ)) / (a : ℝ)) := by
      field_simp
      ring
    rw [heq]
    have h2 : 1 / (a : ℝ) ≤ ((a : ℝ) - (b : ℝ)) / (a : ℝ) := by
      rw [div_le_div_iff_of_pos_right ha0]
      linarith
    linarith
  rw [one_div] at h1
  linarith

lemma poly_lt_two_pow (A_c deg : ℕ) :
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → (A_c : ℝ) * (T : ℝ) ^ deg < (2 : ℝ) ^ T := by
  have hlim : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ deg / (2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt deg (by norm_num)
  have hpos : (0 : ℝ) < 1 / ((A_c : ℝ) + 1) := by positivity
  have hev := hlim.eventually (eventually_lt_nhds hpos)
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨T₀, hT₀⟩
  refine ⟨T₀, fun T hT => ?_⟩
  have h1 := hT₀ T hT
  have h2pow : (0 : ℝ) < (2 : ℝ) ^ T := by positivity
  have hA1 : (0 : ℝ) < (A_c : ℝ) + 1 := by positivity
  have h2 : ((A_c : ℝ) + 1) * (T : ℝ) ^ deg < (2 : ℝ) ^ T := by
    have := (div_lt_div_iff₀ h2pow hA1).mp h1
    linarith
  have hTnonneg : (0 : ℝ) ≤ (T : ℝ) ^ deg := pow_nonneg (Nat.cast_nonneg T) deg
  nlinarith

lemma cramer_integer_comb {s k : ℕ} (_hk : 1 ≤ k)
    (Y : Fin k → (Fin (s + 1) → ℤ)) (z : Fin (s + 1) → ℤ) (B_Y B_z : ℕ)
    (hYlast : ∀ i, Y i (Fin.last s) = 0) (_hzlast : z (Fin.last s) = 0)
    (hYli : LinearIndependent ℚ (fun i j => (Y i j : ℚ)))
    (hzspan : (fun j => (z j : ℚ)) ∈ Submodule.span ℚ (Set.range fun i j => (Y i j : ℚ)))
    (hYbound : ∀ i j, |Y i j| ≤ (B_Y : ℤ)) (hzbound : ∀ j, |z j| ≤ (B_z : ℤ)) :
    ∃ (D : ℤ) (α : Fin k → ℤ), D ≠ 0 ∧
      (∀ j, D * z j = ∑ i : Fin k, α i * Y i j) ∧
      ∀ i, |α i| ≤ (Nat.factorial k : ℤ) * (B_z : ℤ) * (B_Y : ℤ) ^ (k - 1) := by
  let colVec : Fin s → (Fin k → ℚ) := fun j i => (Y i j.castSucc : ℚ)
  have hspan_top : Submodule.span ℚ (Set.range colVec) = ⊤ := by
    by_contra hnt
    have hlt : Submodule.span ℚ (Set.range colVec) < ⊤ := lt_top_iff_ne_top.mpr hnt
    rcases Submodule.exists_le_ker_of_lt_top (Submodule.span ℚ (Set.range colVec)) hlt with
      ⟨φ, hφne, hφker⟩
    let c : Fin k → ℚ := fun i => φ (Pi.single i 1)
    have hsum_zero : ∑ i : Fin k, c i • (fun j => (Y i j : ℚ)) = 0 := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      refine Fin.lastCases ?_ ?_ j
      · simp [hYlast]
      · intro j0
        have hmem : colVec j0 ∈ LinearMap.ker φ :=
          hφker (Submodule.subset_span (Set.mem_range_self j0))
        rw [LinearMap.mem_ker] at hmem
        have hcol_eq : colVec j0 = ∑ i : Fin k, (Y i j0.castSucc : ℚ) • Pi.single i (1 : ℚ) := by
          ext i
          simp [colVec, Finset.sum_apply, Pi.single_apply]
        rw [hcol_eq, map_sum] at hmem
        simp only [map_smul, smul_eq_mul] at hmem
        simpa [c, mul_comm] using hmem
    have hc0 := (Fintype.linearIndependent_iff.mp hYli) c hsum_zero
    apply hφne
    apply LinearMap.ext
    intro v
    have hv : v = ∑ i : Fin k, v i • Pi.single i (1 : ℚ) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum]
    simp [map_smul, c, hc0]
  rcases exists_linearIndependent ℚ (Set.range colVec) with ⟨t, ht_sub, ht_span, ht_li⟩
  have ht_fin : t.Finite := (Set.finite_range colVec).subset ht_sub
  let : Fintype t := ht_fin.fintype
  have hcard_t : Fintype.card t = k := by
    have h1 : Module.finrank ℚ (Submodule.span ℚ (Set.range (Subtype.val : t → Fin k → ℚ))) =
        Fintype.card t := finrank_span_eq_card ht_li
    have h2 : Submodule.span ℚ (Set.range (Subtype.val : t → Fin k → ℚ)) = ⊤ := by
      rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, ht_span, hspan_top]
    rw [h2, finrank_top, Module.finrank_fin_fun] at h1
    exact h1.symm
  let pickT : Fin k → t := fun a => (Fintype.equivFin t).symm ⟨a.val, by omega⟩
  have hpick_inj : Function.Injective pickT := by
    intro a b hab
    have := (Fintype.equivFin t).symm.injective hab
    exact Fin.ext (by simpa using congrArg Fin.val this)
  have hchoose : ∀ a : Fin k, ∃ j : Fin s, colVec j = (pickT a).val := fun a =>
    ht_sub (pickT a).property
  let cols : Fin k → Fin s := fun a => Classical.choose (hchoose a)
  have hcols_spec : ∀ a : Fin k, colVec (cols a) = (pickT a).val := fun a =>
    Classical.choose_spec (hchoose a)
  have hcols_li : LinearIndependent ℚ (fun a => colVec (cols a)) := by
    have hcomp : (fun a => colVec (cols a)) = Subtype.val ∘ pickT := by
      ext a i
      exact congrFun (hcols_spec a) i
    rw [hcomp]
    exact ht_li.comp pickT hpick_inj
  let M : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun i a => Y i (cols a).castSucc
  let M_Q : Matrix (Fin k) (Fin k) ℚ := (Int.castRingHom ℚ).mapMatrix M
  have hMQ_det : M_Q.det ≠ 0 := by
    intro hdet0
    rcases (Matrix.exists_mulVec_eq_zero_iff.mpr hdet0) with ⟨v, hvne, hMv⟩
    have hlin : ∑ a : Fin k, v a • colVec (cols a) = 0 := by
      ext i
      have hi := congrFun hMv i
      simpa [Matrix.mulVec, dotProduct, colVec, M_Q, M, mul_comm] using hi
    apply hvne
    ext a
    exact (Fintype.linearIndependent_iff.mp hcols_li) v hlin a
  let D : ℤ := M.det
  have hD_cast : (D : ℚ) = M_Q.det := RingHom.map_det (Int.castRingHom ℚ) M
  have hD_ne : D ≠ 0 := by
    intro h0
    apply hMQ_det
    rw [← hD_cast, h0, Int.cast_zero]
  rw [← Fintype.range_linearCombination, LinearMap.mem_range] at hzspan
  rcases hzspan with ⟨lam, hlam_comb⟩
  have hlam : ∑ i : Fin k, lam i • (fun j => (Y i j : ℚ)) = (fun j => (z j : ℚ)) := by
    simpa [Fintype.linearCombination_apply] using hlam_comb
  let z_sub : Fin k → ℤ := fun a => z (cols a).castSucc
  let z_subQ : Fin k → ℚ := fun a => (z_sub a : ℚ)
  have hmul : M_Q.transpose.mulVec lam = z_subQ := by
    ext a
    have ha := congrFun hlam (cols a).castSucc
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at ha
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M_Q, M, z_subQ, z_sub, mul_comm]
      using ha
  let α : Fin k → ℤ := M.transpose.cramer z_sub
  have hα_cast : ∀ i : Fin k, (α i : ℚ) = (D : ℚ) * lam i := by
    intro i
    have hc1 : (α i : ℚ) = (M_Q.transpose.cramer z_subQ) i := by
      simp only [α, z_subQ, Matrix.cramer_apply]
      have hu : M_Q.transpose.updateCol i (fun a => (z_sub a : ℚ)) =
          (Int.castRingHom ℚ).mapMatrix (M.transpose.updateCol i z_sub) := by
        ext r c
        by_cases hci : c = i
        · simp [hci]
        · simp [hci, M_Q]
      rw [hu, ← RingHom.map_det (Int.castRingHom ℚ)]
      rfl
    have hc2 : M_Q.transpose.cramer z_subQ = M_Q.transpose.det • lam := by
      rw [← hmul, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
        Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hc3 := congrFun hc2 i
    rw [hc1, hc3, Pi.smul_apply, smul_eq_mul, Matrix.det_transpose, hD_cast]
  refine ⟨D, α, hD_ne, ?_, ?_⟩
  · intro j
    apply Int.cast_injective (α := ℚ)
    have hlamj := congrFun hlam j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hlamj
    push_cast
    rw [← hlamj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hα_cast i]
    ring
  · intro i
    dsimp [α]
    rw [Matrix.cramer_apply, Matrix.det_apply]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hterm : ∀ σ : Equiv.Perm (Fin k),
        |(Equiv.Perm.sign σ : ℤˣ) • ∏ c : Fin k, (M.transpose.updateCol i z_sub) (σ c) c| ≤
          (B_z : ℤ) * (B_Y : ℤ) ^ (k - 1) := by
      intro σ
      rw [Units.smul_def, smul_eq_mul, abs_mul]
      have hsign : |((Equiv.Perm.sign σ : ℤˣ) : ℤ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
      rw [hsign, one_mul]
      let g : Fin k → ℤ := fun c => (M.transpose.updateCol i z_sub) (σ c) c
      rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ i), abs_mul]
      have hgi : |g i| ≤ (B_z : ℤ) := by
        simpa [g, Matrix.updateCol_apply, z_sub] using hzbound (cols (σ i)).castSucc
      have hprod_le : |∏ c ∈ Finset.univ.erase i, g c| ≤ (B_Y : ℤ) ^ (k - 1) := by
        have hcard : (Finset.univ.erase i).card = k - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
        rw [← hcard]
        refine abs_prod_le_pow _ g (B_Y : ℤ) (Int.natCast_nonneg B_Y) fun c hc => ?_
        have hci : c ≠ i := (Finset.mem_erase.mp hc).1
        simpa [g, Matrix.updateCol_apply, hci, M] using hYbound c (cols (σ c)).castSucc
      exact mul_le_mul hgi hprod_le (abs_nonneg _) (Int.natCast_nonneg B_z)
    have hsum := Finset.sum_le_sum fun σ (_ : σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k)))) =>
      hterm σ
    refine le_trans hsum ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    simp [mul_assoc]

end Helpers

structure Context where
  r : ℝ
  hr : 1 < r
  hnotint : ∀ m : ℤ, r ≠ m
  s : ℕ
  hs : 1 ≤ s
  p : Fin s → ℕ
  hp_prime : ∀ i, (p i).Prime
  hp_inj : Function.Injective p
  hprod : ∀ n, Nat.floor (r ^ n) = ∏ i : Fin s, (p i) ^ ((Nat.floor (r ^ n)).factorization (p i))

section Contradiction

variable (ctx : Context)

private noncomputable def A (n : ℕ) : ℕ := Nat.floor (ctx.r ^ n)

private noncomputable def e (n : ℕ) (i : Fin ctx.s) : ℕ := (A ctx n).factorization (ctx.p i)

private def Pnat : ℕ := ∏ i : Fin ctx.s, ctx.p i

private noncomputable def wZ (n : ℕ) : Fin (ctx.s + 1) → ℤ :=
  Fin.snoc (fun i : Fin ctx.s => (e ctx n i : ℤ)) (-(n : ℤ))

private noncomputable def w (n : ℕ) : Fin (ctx.s + 1) → ℚ := fun j => (wZ ctx n j : ℚ)

private noncomputable def u : Fin (ctx.s + 1) → ℝ :=
  Fin.snoc (fun i : Fin ctx.s => Real.log (ctx.p i : ℝ)) (Real.log ctx.r)

private noncomputable def dotU (v : Fin (ctx.s + 1) → ℤ) : ℝ :=
  ∑ j : Fin (ctx.s + 1), (v j : ℝ) * u ctx j

private noncomputable def spanInterval (L R : ℕ) : Submodule ℚ (Fin (ctx.s + 1) → ℚ) :=
  Submodule.span ℚ (w ctx '' Set.Icc L R)

private lemma A_pos (n : ℕ) : 1 ≤ A ctx n := by
  dsimp [A]
  exact (Nat.one_le_floor_iff (ctx.r ^ n)).mpr (one_le_pow₀ ctx.hr.le)

private lemma p_ge_two (i : Fin ctx.s) : 2 ≤ ctx.p i := (ctx.hp_prime i).two_le

private lemma p_le_Pnat (i : Fin ctx.s) : ctx.p i ≤ Pnat ctx := by
  dsimp [Pnat]
  have hpos : 0 < ∏ j ∈ Finset.univ.erase i, ctx.p j :=
    Finset.prod_pos fun j _ => (ctx.hp_prime j).pos
  rw [← Finset.mul_prod_erase Finset.univ ctx.p (Finset.mem_univ i)]
  exact Nat.le_mul_of_pos_right _ hpos

private lemma two_le_Pnat : 2 ≤ Pnat ctx := by
  let i0 : Fin ctx.s := ⟨0, ctx.hs⟩
  exact le_trans (p_ge_two ctx i0) (p_le_Pnat ctx i0)

private lemma prod_p_factorization_apply (f : Fin ctx.s → ℕ) (i₀ : Fin ctx.s) :
    (∏ i : Fin ctx.s, ctx.p i ^ f i).factorization (ctx.p i₀) = f i₀ := by
  rw [Nat.factorization_prod fun i _ => pow_ne_zero _ (ctx.hp_prime i).ne_zero]
  rw [Finsupp.finsetSum_apply]
  have heach : ∀ i : Fin ctx.s, (ctx.p i ^ f i).factorization (ctx.p i₀) =
      if i = i₀ then f i else 0 := by
    intro i
    rw [(ctx.hp_prime i).factorization_pow, Finsupp.single_apply]
    simp [ctx.hp_inj.eq_iff]
  simp_rw [heach]
  simp

private lemma entry_bound :
    ∃ C₀ : ℕ, 1 ≤ C₀ ∧ ∀ n : ℕ, ∀ j : Fin (ctx.s + 1), |wZ ctx n j| ≤ (C₀ : ℤ) * (n : ℤ) := by
  have hr0 : 0 ≤ ctx.r := le_trans zero_le_one ctx.hr.le
  have hlim : Filter.Tendsto (fun k : ℕ => (2 : ℝ) ^ k) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hev := hlim.eventually (Filter.eventually_ge_atTop ctx.r)
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨C1, hC1⟩
  refine ⟨max C1 1, le_max_right _ _, fun n j => ?_⟩
  refine Fin.lastCases ?_ ?_ j
  · simp only [wZ, Fin.snoc_last, abs_neg, Int.abs_natCast]
    have hC0 : (1 : ℤ) ≤ (max C1 1 : ℕ) := by exact_mod_cast le_max_right C1 1
    nlinarith [Int.natCast_nonneg n]
  · intro i
    simp only [wZ, Fin.snoc_castSucc, Int.abs_natCast]
    have hp2 : 2 ≤ ctx.p i := p_ge_two ctx i
    have hdvd : ctx.p i ^ e ctx n i ∣ A ctx n := by
      dsimp [A, e]
      conv_rhs => rw [ctx.hprod n]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hpow_le : 2 ^ e ctx n i ≤ A ctx n :=
      le_trans (Nat.pow_le_pow_left hp2 _) (Nat.le_of_dvd (A_pos ctx n) hdvd)
    have hr_le : ctx.r ≤ (2 : ℝ) ^ (max C1 1) := hC1 _ (le_max_left _ _)
    have hreal : ((2 ^ e ctx n i : ℕ) : ℝ) ≤ ((2 ^ ((max C1 1) * n) : ℕ) : ℝ) := by
      calc
        ((2 ^ e ctx n i : ℕ) : ℝ) ≤ (A ctx n : ℝ) := by exact_mod_cast hpow_le
        _ ≤ ctx.r ^ n := Nat.floor_le (pow_nonneg hr0 n)
        _ ≤ ((2 : ℝ) ^ (max C1 1)) ^ n := pow_le_pow_left₀ hr0 hr_le n
        _ = ((2 ^ ((max C1 1) * n) : ℕ) : ℝ) := by push_cast; rw [← pow_mul]
    have hnat : e ctx n i ≤ (max C1 1) * n := by
      have hpow2 : 2 ^ e ctx n i ≤ 2 ^ ((max C1 1) * n) := by exact_mod_cast hreal
      exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow2
    exact_mod_cast hnat

private lemma dotU_wZ_eq (n : ℕ) :
    dotU ctx (wZ ctx n) = Real.log (A ctx n : ℝ) - Real.log (ctx.r ^ n) := by
  dsimp [dotU]
  rw [Fin.sum_univ_castSucc]
  simp only [wZ, u, Fin.snoc_castSucc, Fin.snoc_last, Int.cast_natCast, Int.cast_neg]
  have hlogA : Real.log (A ctx n : ℝ) = ∑ i : Fin ctx.s, (e ctx n i : ℝ) * Real.log (ctx.p i : ℝ) := by
    have hAprod : (A ctx n : ℝ) = ∏ i : Fin ctx.s, (ctx.p i : ℝ) ^ e ctx n i := by
      dsimp [A, e]
      conv_lhs => rw [ctx.hprod n]
      push_cast
      rfl
    rw [hAprod, Real.log_prod]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.log_pow]
    · intro i _
      have hp0 : (0 : ℝ) < (ctx.p i : ℝ) := by exact_mod_cast (ctx.hp_prime i).pos
      exact pow_ne_zero _ hp0.ne'
  rw [← hlogA, Real.log_pow]
  ring

private lemma dotU_wZ_bound :
    ∃ N_two : ℕ, 1 ≤ N_two ∧ ∀ n : ℕ, N_two ≤ n → |dotU ctx (wZ ctx n)| ≤ 2 / ctx.r ^ n := by
  have hrpos0 : 0 < ctx.r := lt_trans zero_lt_one ctx.hr
  have hlim : Filter.Tendsto (fun n : ℕ => ctx.r ^ n) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt ctx.hr
  have hev := hlim.eventually (Filter.eventually_ge_atTop (2 : ℝ))
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N1, hN1⟩
  refine ⟨max N1 1, le_max_right _ _, fun n hn => ?_⟩
  have hr2 : 2 ≤ ctx.r ^ n := hN1 n (le_trans (le_max_left _ _) hn)
  have hrpos : 0 < ctx.r ^ n := pow_pos hrpos0 n
  have hA_le : (A ctx n : ℝ) ≤ ctx.r ^ n := Nat.floor_le hrpos.le
  have hlt_A1 : ctx.r ^ n < (A ctx n : ℝ) + 1 := Nat.lt_floor_add_one (ctx.r ^ n)
  have hA_gt_half : ctx.r ^ n / 2 < (A ctx n : ℝ) := by linarith
  have hA_pos : 0 < (A ctx n : ℝ) := by linarith
  have hdiv_ge : 1 ≤ ctx.r ^ n / (A ctx n : ℝ) := (one_le_div hA_pos).mpr hA_le
  have hlog_nonneg : 0 ≤ Real.log (ctx.r ^ n / (A ctx n : ℝ)) := Real.log_nonneg hdiv_ge
  have hdot : dotU ctx (wZ ctx n) = -Real.log (ctx.r ^ n / (A ctx n : ℝ)) := by
    rw [dotU_wZ_eq, Real.log_div hrpos.ne' hA_pos.ne']
    ring
  rw [hdot, abs_neg, abs_of_nonneg hlog_nonneg]
  have hle1 : Real.log (ctx.r ^ n / (A ctx n : ℝ)) ≤ ctx.r ^ n / (A ctx n : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hrpos hA_pos)
  have hle2 : ctx.r ^ n / (A ctx n : ℝ) - 1 = (ctx.r ^ n - (A ctx n : ℝ)) / (A ctx n : ℝ) := by
    field_simp
  have hle3 : (ctx.r ^ n - (A ctx n : ℝ)) / (A ctx n : ℝ) ≤ 1 / (ctx.r ^ n / 2) := by
    have hnum : ctx.r ^ n - (A ctx n : ℝ) ≤ 1 := by linarith
    have hden_pos : 0 < ctx.r ^ n / 2 := by positivity
    calc
      (ctx.r ^ n - (A ctx n : ℝ)) / (A ctx n : ℝ) ≤ 1 / (A ctx n : ℝ) :=
        div_le_div_of_nonneg_right hnum hA_pos.le
      _ ≤ 1 / (ctx.r ^ n / 2) :=
        one_div_le_one_div_of_le hden_pos hA_gt_half.le
  have hle4 : 1 / (ctx.r ^ n / 2) = 2 / ctx.r ^ n := by ring
  linarith

private lemma dotU_sub_mul (a b : ℤ) (m n : ℕ) :
    dotU ctx (fun j => a * wZ ctx m j - b * wZ ctx n j) =
      (a : ℝ) * dotU ctx (wZ ctx m) - (b : ℝ) * dotU ctx (wZ ctx n) := by
  dsimp [dotU]
  push_cast
  simp_rw [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]

private lemma liouville_bound (z : Fin (ctx.s + 1) → ℤ) (B : ℕ)
    (hzlast : z (Fin.last ctx.s) = 0) (hzne : z ≠ 0) (hzbd : ∀ j, |z j| ≤ (B : ℤ)) :
    ((Pnat ctx : ℝ) ^ (ctx.s * B))⁻¹ ≤ |dotU ctx z| := by
  let U : ℕ := ∏ i : Fin ctx.s, ctx.p i ^ (z i.castSucc).toNat
  let V : ℕ := ∏ i : Fin ctx.s, ctx.p i ^ (-z i.castSucc).toNat
  have hUpos : 1 ≤ U := Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ =>
    pow_ne_zero _ (ctx.hp_prime i).ne_zero)
  have hVpos : 1 ≤ V := Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ =>
    pow_ne_zero _ (ctx.hp_prime i).ne_zero)
  have hdot : dotU ctx z = Real.log (U : ℝ) - Real.log (V : ℝ) := by
    dsimp [dotU]
    rw [Fin.sum_univ_castSucc, hzlast]
    simp only [Int.cast_zero, zero_mul, add_zero, u, Fin.snoc_castSucc]
    have hUR : (U : ℝ) = ∏ i : Fin ctx.s, (ctx.p i : ℝ) ^ (z i.castSucc).toNat := by
      dsimp [U]; push_cast; rfl
    have hVR : (V : ℝ) = ∏ i : Fin ctx.s, (ctx.p i : ℝ) ^ (-z i.castSucc).toNat := by
      dsimp [V]; push_cast; rfl
    have hlogU : Real.log (U : ℝ) =
        ∑ i : Fin ctx.s, ((z i.castSucc).toNat : ℝ) * Real.log (ctx.p i : ℝ) := by
      rw [hUR, Real.log_prod]
      · refine Finset.sum_congr rfl fun i _ => ?_; rw [Real.log_pow]
      · intro i _; exact pow_ne_zero _ (by exact_mod_cast (ctx.hp_prime i).ne_zero)
    have hlogV : Real.log (V : ℝ) =
        ∑ i : Fin ctx.s, ((-z i.castSucc).toNat : ℝ) * Real.log (ctx.p i : ℝ) := by
      rw [hVR, Real.log_prod]
      · refine Finset.sum_congr rfl fun i _ => ?_; rw [Real.log_pow]
      · intro i _; exact pow_ne_zero _ (by exact_mod_cast (ctx.hp_prime i).ne_zero)
    rw [hlogU, hlogV, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hzsplit : z i.castSucc = ((z i.castSucc).toNat : ℤ) - ((-z i.castSucc).toNat : ℤ) := by
      omega
    have hzsplitR : (z i.castSucc : ℝ) = ((z i.castSucc).toNat : ℝ) - ((-z i.castSucc).toNat : ℝ) := by
      exact_mod_cast hzsplit
    rw [hzsplitR, sub_mul]
  have hUV_ne : U ≠ V := by
    have hex : ∃ i₀ : Fin ctx.s, z i₀.castSucc ≠ 0 := by
      by_contra hnone
      push Not at hnone
      apply hzne
      ext j
      refine Fin.lastCases hzlast hnone j
    rcases hex with ⟨i₀, hi₀⟩
    intro hUV
    have hfac := congrArg (fun m => Nat.factorization m (ctx.p i₀)) hUV
    rw [prod_p_factorization_apply ctx _ i₀, prod_p_factorization_apply ctx _ i₀] at hfac
    omega
  have hU_le : U ≤ Pnat ctx ^ (ctx.s * B) := by
    dsimp [U]
    have h1 : ∏ i : Fin ctx.s, ctx.p i ^ (z i.castSucc).toNat ≤ ∏ _i : Fin ctx.s, Pnat ctx ^ B := by
      refine Finset.prod_le_prod' fun i _ => ?_
      have hbi : (z i.castSucc).toNat ≤ B := by
        rcases abs_le.mp (hzbd i.castSucc) with ⟨_, hhi⟩
        omega
      exact le_trans (Nat.pow_le_pow_left (p_le_Pnat ctx i) _)
        (Nat.pow_le_pow_right (by have := two_le_Pnat ctx; omega : 0 < Pnat ctx) hbi)
    simpa [Finset.prod_const, Finset.card_fin, ← pow_mul, mul_comm] using h1
  have hV_le : V ≤ Pnat ctx ^ (ctx.s * B) := by
    dsimp [V]
    have h1 : ∏ i : Fin ctx.s, ctx.p i ^ (-z i.castSucc).toNat ≤ ∏ _i : Fin ctx.s, Pnat ctx ^ B := by
      refine Finset.prod_le_prod' fun i _ => ?_
      have hbi : (-z i.castSucc).toNat ≤ B := by
        rcases abs_le.mp (hzbd i.castSucc) with ⟨hlo, _⟩
        omega
      exact le_trans (Nat.pow_le_pow_left (p_le_Pnat ctx i) _)
        (Nat.pow_le_pow_right (by have := two_le_Pnat ctx; omega : 0 < Pnat ctx) hbi)
    simpa [Finset.prod_const, Finset.card_fin, ← pow_mul, mul_comm] using h1
  rw [hdot]
  rcases Nat.lt_or_gt_of_ne hUV_ne with hUV | hVU
  · have hge := abs_log_sub_log_ge hUpos hUV
    have hV_leR : (V : ℝ) ≤ (Pnat ctx : ℝ) ^ (ctx.s * B) := by exact_mod_cast hV_le
    have hVposR : (0 : ℝ) < (V : ℝ) := by exact_mod_cast hVpos
    have hinv : ((Pnat ctx : ℝ) ^ (ctx.s * B))⁻¹ ≤ (V : ℝ)⁻¹ :=
      inv_anti₀ hVposR hV_leR
    have hle_abs : (V : ℝ)⁻¹ ≤ |Real.log (U : ℝ) - Real.log (V : ℝ)| := by
      calc
        (V : ℝ)⁻¹ ≤ Real.log (V : ℝ) - Real.log (U : ℝ) := hge
        _ ≤ |Real.log (V : ℝ) - Real.log (U : ℝ)| := le_abs_self _
        _ = |Real.log (U : ℝ) - Real.log (V : ℝ)| := abs_sub_comm _ _
    exact le_trans hinv hle_abs
  · have hge := abs_log_sub_log_ge hVpos hVU
    have hU_leR : (U : ℝ) ≤ (Pnat ctx : ℝ) ^ (ctx.s * B) := by exact_mod_cast hU_le
    have hUposR : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hUpos
    have hinv : ((Pnat ctx : ℝ) ^ (ctx.s * B))⁻¹ ≤ (U : ℝ)⁻¹ :=
      inv_anti₀ hUposR hU_leR
    have hle_abs : (U : ℝ)⁻¹ ≤ |Real.log (U : ℝ) - Real.log (V : ℝ)| :=
      le_trans hge (le_abs_self _)
    exact le_trans hinv hle_abs

private lemma consec_linIndep (N_two : ℕ) :
    ∃ N_base : ℕ, max N_two 2 ≤ N_base ∧
      ∀ m : ℕ, N_base ≤ m → LinearIndependent ℚ ![w ctx m, w ctx (m + 1)] := by
  have hr0 : 0 ≤ ctx.r := le_trans zero_le_one ctx.hr.le
  let δ : ℝ := ctx.r - (Nat.floor ctx.r : ℝ)
  have hδ_pos : 0 < δ := by
    have hle : (Nat.floor ctx.r : ℝ) ≤ ctx.r := Nat.floor_le hr0
    have hne : ctx.r ≠ (Nat.floor ctx.r : ℝ) := by
      simpa using ctx.hnotint (Nat.floor ctx.r)
    have hlt : (Nat.floor ctx.r : ℝ) < ctx.r := lt_of_le_of_ne hle hne.symm
    linarith
  have hlim : Filter.Tendsto (fun n : ℕ => ctx.r ^ n) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt ctx.hr
  have hev := hlim.eventually (Filter.eventually_ge_atTop (1 / δ))
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N1, hN1⟩
  refine ⟨max (N1 + 1) (max N_two 2), le_max_right _ _, fun m hm => ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro g hsum
  have hm2 : 2 ≤ m := le_trans (le_trans (le_max_right N_two 2) (le_max_right _ _)) hm
  have hmN1 : N1 ≤ m - 1 := by
    have := le_trans (le_max_left _ _) hm
    omega
  have hr_pow : 1 / δ ≤ ctx.r ^ (m - 1) := hN1 (m - 1) hmN1
  have hlast := congrFun hsum (Fin.last ctx.s)
  simp only [Finset.sum_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.smul_apply, smul_eq_mul, Pi.zero_apply, w, wZ, Fin.snoc_last,
    Int.cast_neg, Int.cast_natCast] at hlast
  have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  by_cases hg1 : g 1 = 0
  · have hg0 : g 0 = 0 := by
      have : g 0 * -(m : ℚ) = 0 := by simpa [hg1] using hlast
      rcases mul_eq_zero.mp this with h0 | hm0
      · exact h0
      · exfalso; exact hmQ (by linarith)
    intro i; fin_cases i <;> assumption
  · exfalso
    have hrelQ : g 0 * (m : ℚ) = -g 1 * ((m + 1 : ℕ) : ℚ) := by
      push_cast at hlast ⊢
      linarith
    have hnat_eq : ∀ i : Fin ctx.s, (m + 1) * e ctx m i = m * e ctx (m + 1) i := by
      intro i
      have hi := congrFun hsum i.castSucc
      simp only [Finset.sum_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply, w, wZ, Fin.snoc_castSucc, Int.cast_natCast] at hi
      have hi2 : (g 0 * (m : ℚ)) * (e ctx m i : ℚ) + (g 1 * (m : ℚ)) * (e ctx (m + 1) i : ℚ) = 0 := by
        calc
          (g 0 * (m : ℚ)) * (e ctx m i : ℚ) + (g 1 * (m : ℚ)) * (e ctx (m + 1) i : ℚ) =
              (m : ℚ) * (g 0 * (e ctx m i : ℚ) + g 1 * (e ctx (m + 1) i : ℚ)) := by ring
          _ = 0 := by rw [hi, mul_zero]
      rw [hrelQ] at hi2
      have hi3 : (g 1 : ℚ) * (((m + 1 : ℕ) : ℚ) * (e ctx m i : ℚ) - (m : ℚ) * (e ctx (m + 1) i : ℚ)) = 0 := by
        linarith
      rcases mul_eq_zero.mp hi3 with h0 | hdiff
      · exact (hg1 h0).elim
      · have hq : ((m + 1 : ℕ) : ℚ) * (e ctx m i : ℚ) = (m : ℚ) * (e ctx (m + 1) i : ℚ) := sub_eq_zero.mp hdiff
        exact_mod_cast hq
    have hdvd : ∀ i : Fin ctx.s, m ∣ e ctx m i := by
      intro i
      have hcop : Nat.Coprime m (m + 1) :=
        Nat.coprime_self_add_right.mpr (Nat.coprime_one_right m)
      exact hcop.dvd_of_dvd_mul_left ⟨e ctx (m + 1) i, hnat_eq i⟩
    let α : Fin ctx.s → ℕ := fun i => e ctx m i / m
    have hmulα : ∀ i : Fin ctx.s, e ctx m i = m * α i := fun i =>
      (Nat.mul_div_cancel' (hdvd i)).symm
    let K : ℕ := ∏ i : Fin ctx.s, ctx.p i ^ α i
    have hAm_eq : A ctx m = K ^ m := by
      dsimp [A, e, K]
      rw [ctx.hprod m]
      calc
        ∏ i : Fin ctx.s, ctx.p i ^ e ctx m i = ∏ i : Fin ctx.s, ctx.p i ^ (m * α i) := by
          refine Finset.prod_congr rfl fun i _ => by rw [hmulα i]
        _ = ∏ i : Fin ctx.s, (ctx.p i ^ α i) ^ m := by
          refine Finset.prod_congr rfl fun i _ => by rw [pow_mul']
        _ = (∏ i : Fin ctx.s, ctx.p i ^ α i) ^ m := Finset.prod_pow Finset.univ m _
    have hKnn : 0 ≤ (K : ℝ) := Nat.cast_nonneg K
    have hKpow_le : (K : ℝ) ^ m ≤ ctx.r ^ m := by
      have : ((A ctx m : ℕ) : ℝ) ≤ ctx.r ^ m := Nat.floor_le (pow_nonneg hr0 m)
      simpa [hAm_eq] using this
    have hK_le_r : (K : ℝ) ≤ ctx.r :=
      le_of_pow_le_pow_left₀ (by omega : m ≠ 0) hr0 hKpow_le
    have hK_le_floor : K ≤ Nat.floor ctx.r := Nat.le_floor hK_le_r
    have hδ_le : δ ≤ ctx.r - (K : ℝ) := by
      have : (K : ℝ) ≤ (Nat.floor ctx.r : ℝ) := by exact_mod_cast hK_le_floor
      dsimp [δ]
      linarith
    have hrm_lt : ctx.r ^ m < (K : ℝ) ^ m + 1 := by
      have hfl1 := Nat.lt_floor_add_one (ctx.r ^ m)
      have hfl2 : (Nat.floor (ctx.r ^ m) : ℝ) = (K : ℝ) ^ m := by exact_mod_cast hAm_eq
      linarith
    have hgeom := geom_sum₂_mul ctx.r (K : ℝ) m
    have hterm_le : ctx.r ^ (m - 1) ≤ ∑ j ∈ Finset.range m, ctx.r ^ j * (K : ℝ) ^ (m - 1 - j) := by
      have hmem : m - 1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
      have hsingle := Finset.single_le_sum (f := fun j => ctx.r ^ j * (K : ℝ) ^ (m - 1 - j))
        (fun j _ => mul_nonneg (pow_nonneg hr0 _) (pow_nonneg hKnn _)) hmem
      have heq : ctx.r ^ (m - 1) * (K : ℝ) ^ (m - 1 - (m - 1)) = ctx.r ^ (m - 1) := by simp
      linarith [hsingle, heq]
    have hsub_nn : 0 ≤ ctx.r - (K : ℝ) := sub_nonneg.mpr hK_le_r
    have hmul_lt : (ctx.r - (K : ℝ)) * ctx.r ^ (m - 1) < 1 := by
      calc
        (ctx.r - (K : ℝ)) * ctx.r ^ (m - 1) ≤
            (ctx.r - (K : ℝ)) * ∑ j ∈ Finset.range m, ctx.r ^ j * (K : ℝ) ^ (m - 1 - j) :=
          mul_le_mul_of_nonneg_left hterm_le hsub_nn
        _ = ctx.r ^ m - (K : ℝ) ^ m := by rw [mul_comm, hgeom]
        _ < 1 := by linarith
    have h1_le : 1 ≤ δ * ctx.r ^ (m - 1) := by
      have := mul_le_mul_of_nonneg_left hr_pow hδ_pos.le
      have hdiv : δ * (1 / δ) = 1 := by field_simp [hδ_pos.ne']
      linarith
    have h2_le : δ * ctx.r ^ (m - 1) ≤ (ctx.r - (K : ℝ)) * ctx.r ^ (m - 1) :=
      mul_le_mul_of_nonneg_right hδ_le (pow_nonneg hr0 _)
    linarith

private lemma extract_linIndep_from_interval (L R m : ℕ)
    (hdim : m ≤ Module.finrank ℚ (spanInterval ctx L R)) :
    ∃ idx : Fin m → ℕ, (∀ i, idx i ∈ Set.Icc L R) ∧ LinearIndependent ℚ (fun i => w ctx (idx i)) := by
  rcases exists_linearIndependent ℚ (w ctx '' Set.Icc L R) with ⟨t, ht_sub, ht_span, ht_li⟩
  have ht_fin : t.Finite := ((Set.finite_Icc L R).image (w ctx)).subset ht_sub
  let : Fintype t := ht_fin.fintype
  have hcard : Fintype.card t = Module.finrank ℚ (spanInterval ctx L R) := by
    have h1 : Module.finrank ℚ (Submodule.span ℚ (Set.range (Subtype.val : t → Fin (ctx.s + 1) → ℚ))) =
        Fintype.card t := finrank_span_eq_card ht_li
    have h2 : Submodule.span ℚ (Set.range (Subtype.val : t → Fin (ctx.s + 1) → ℚ)) = spanInterval ctx L R := by
      rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, ht_span]
      rfl
    rw [h2] at h1
    exact h1.symm
  let pickT : Fin m → t := fun i => (Fintype.equivFin t).symm ⟨i.val, by omega⟩
  have hpick_inj : Function.Injective pickT := by
    intro a b hab
    have := (Fintype.equivFin t).symm.injective hab
    exact Fin.ext (by simpa using congrArg Fin.val this)
  have hmem : ∀ i : Fin m, ∃ n ∈ Set.Icc L R, w ctx n = (pickT i).val := fun i =>
    ht_sub (pickT i).property
  let idx : Fin m → ℕ := fun i => Classical.choose (hmem i)
  refine ⟨idx, fun i => (Classical.choose_spec (hmem i)).1, ?_⟩
  have hcomp : (fun i => w ctx (idx i)) = Subtype.val ∘ pickT := by
    ext i j
    exact congrFun (Classical.choose_spec (hmem i)).2 j
  rw [hcomp]
  exact ht_li.comp pickT hpick_inj

private lemma spanInterval_mono {L₁ R₁ L₂ R₂ : ℕ} (hL : L₂ ≤ L₁) (hR : R₁ ≤ R₂) :
    spanInterval ctx L₁ R₁ ≤ spanInterval ctx L₂ R₂ := by
  refine Submodule.span_mono ?_
  intro v hv
  rcases hv with ⟨n, hn, rfl⟩
  exact ⟨n, ⟨le_trans hL hn.1, le_trans hn.2 hR⟩, rfl⟩

private lemma finrank_spanInterval_mono {L₁ R₁ L₂ R₂ : ℕ} (hL : L₂ ≤ L₁) (hR : R₁ ≤ R₂) :
    Module.finrank ℚ (spanInterval ctx L₁ R₁) ≤ Module.finrank ℚ (spanInterval ctx L₂ R₂) := by
  have : FiniteDimensional ℚ ↥(spanInterval ctx L₂ R₂) :=
    FiniteDimensional.finiteDimensional_submodule _
  exact Submodule.finrank_mono (spanInterval_mono ctx hL hR)

private lemma build_z (k C₀ L T R : ℕ) (hk1 : 1 ≤ k) (hL1 : 1 ≤ L) (hTR : T ≤ R)
    (hC₀_bd : ∀ n j, |wZ ctx n j| ≤ (C₀ : ℤ) * (n : ℤ))
    (n : Fin (k + 1) → ℕ) (hn_mem : ∀ i, n i ∈ Set.Icc L T)
    (hn_li : LinearIndependent ℚ (fun i => w ctx (n i))) :
    ∃ z : Fin (ctx.s + 1) → ℤ,
      z (Fin.last ctx.s) = 0 ∧ z ≠ 0 ∧ (∀ j, |z j| ≤ ((2 * C₀ * T ^ 2 : ℕ) : ℤ)) ∧
        (fun j => (z j : ℚ)) ∈ spanInterval ctx L R ∧
        (fun j => (z j : ℚ)) ≠ 0 ∧ w ctx (n ⟨0, by omega⟩) ∈ spanInterval ctx L R ∧
        w ctx (n ⟨0, by omega⟩) (Fin.last ctx.s) ≠ 0 := by
  let i0 : Fin (k + 1) := ⟨0, by omega⟩
  let i1 : Fin (k + 1) := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by
    intro h
    have hval : (0 : ℕ) = 1 := congrArg Fin.val h
    exact absurd hval (by decide)
  let z : Fin (ctx.s + 1) → ℤ := fun j =>
    (n i1 : ℤ) * wZ ctx (n i0) j - (n i0 : ℤ) * wZ ctx (n i1) j
  have hz_last : z (Fin.last ctx.s) = 0 := by
    simp only [z, wZ, Fin.snoc_last]
    ring
  have hni0_pos : 1 ≤ n i0 := le_trans hL1 (hn_mem i0).1
  have hz_ne : z ≠ 0 := by
    intro hz0
    let coeff : Fin (k + 1) → ℚ := fun i =>
      if i = i0 then (n i1 : ℚ) else if i = i1 then -(n i0 : ℚ) else 0
    have hsum0 : ∑ i : Fin (k + 1), coeff i • w ctx (n i) = 0 := by
      ext j
      have hzj := congrArg (fun f : Fin (ctx.s + 1) → ℤ => (f j : ℚ)) hz0
      have hpair : ∑ i : Fin (k + 1), coeff i * w ctx (n i) j =
          coeff i0 * w ctx (n i0) j + coeff i1 * w ctx (n i1) j := by
        have he0 : ∑ i ∈ Finset.univ.erase i0, coeff i * w ctx (n i) j =
            coeff i1 * w ctx (n i1) j := by
          have hmem1 : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩
          rw [← Finset.add_sum_erase _ _ hmem1]
          have hrest : ∑ i ∈ (Finset.univ.erase i0).erase i1, coeff i * w ctx (n i) j = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            have hi1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
            have hi0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
            simp [coeff, hi0, hi1]
          rw [hrest, add_zero]
        rw [← Finset.add_sum_erase Finset.univ (fun i => coeff i * w ctx (n i) j) (Finset.mem_univ i0),
          he0]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [hpair]
      simp only [coeff, hi01.symm, ↓reduceIte]
      simpa [z, w, sub_eq_add_neg, neg_mul] using hzj
    have hc0 := (Fintype.linearIndependent_iff.mp hn_li) coeff hsum0 i0
    simp only [coeff, ↓reduceIte] at hc0
    have hne0 : (n i1 : ℚ) ≠ 0 := by
      have : 1 ≤ n i1 := le_trans hL1 (hn_mem i1).1
      exact_mod_cast (by omega : n i1 ≠ 0)
    exact hne0 hc0
  have hz_bd : ∀ j, |z j| ≤ ((2 * C₀ * T ^ 2 : ℕ) : ℤ) := by
    intro j
    have h0 := hC₀_bd (n i0) j
    have h1 := hC₀_bd (n i1) j
    have hn0T : (n i0 : ℤ) ≤ (T : ℤ) := by exact_mod_cast (hn_mem i0).2
    have hn1T : (n i1 : ℤ) ≤ (T : ℤ) := by exact_mod_cast (hn_mem i1).2
    have hp0 : (0 : ℤ) ≤ (n i0 : ℤ) := Int.natCast_nonneg _
    have hp1 : (0 : ℤ) ≤ (n i1 : ℤ) := Int.natCast_nonneg _
    have hC0Z : (0 : ℤ) ≤ (C₀ : ℤ) := Int.natCast_nonneg _
    have hm0 : |(n i1 : ℤ) * wZ ctx (n i0) j| ≤ (C₀ : ℤ) * (T : ℤ) ^ 2 := by
      rw [abs_mul, abs_of_nonneg hp1]
      have := mul_le_mul hn1T (le_trans h0 (mul_le_mul_of_nonneg_left hn0T hC0Z)) (abs_nonneg _) (Int.natCast_nonneg _)
      nlinarith
    have hm1 : |(n i0 : ℤ) * wZ ctx (n i1) j| ≤ (C₀ : ℤ) * (T : ℤ) ^ 2 := by
      rw [abs_mul, abs_of_nonneg hp0]
      have := mul_le_mul hn0T (le_trans h1 (mul_le_mul_of_nonneg_left hn1T hC0Z)) (abs_nonneg _) (Int.natCast_nonneg _)
      nlinarith
    have htri := abs_sub ((n i1 : ℤ) * wZ ctx (n i0) j) ((n i0 : ℤ) * wZ ctx (n i1) j)
    push_cast
    linarith
  have hLT_le : spanInterval ctx L T ≤ spanInterval ctx L R := spanInterval_mono ctx le_rfl hTR
  have h0V : w ctx (n i0) ∈ spanInterval ctx L R := hLT_le (Submodule.subset_span ⟨n i0, hn_mem i0, rfl⟩)
  have h1V : w ctx (n i1) ∈ spanInterval ctx L R := hLT_le (Submodule.subset_span ⟨n i1, hn_mem i1, rfl⟩)
  have hzQ_in_V : (fun j => (z j : ℚ)) ∈ spanInterval ctx L R := by
    have hzQ_eq : (fun j => (z j : ℚ)) = (n i1 : ℚ) • w ctx (n i0) - (n i0 : ℚ) • w ctx (n i1) := by
      ext j; simp [z, w]
    rw [hzQ_eq]
    exact (spanInterval ctx L R).sub_mem ((spanInterval ctx L R).smul_mem _ h0V)
      ((spanInterval ctx L R).smul_mem _ h1V)
  refine ⟨z, hz_last, hz_ne, hz_bd, hzQ_in_V, ?_, h0V, ?_⟩
  · intro hzQ0
    apply hz_ne
    ext j
    exact Int.cast_injective (α := ℚ) (congrFun hzQ0 j)
  · simp only [w, wZ, Fin.snoc_last, Int.cast_neg, Int.cast_natCast, neg_ne_zero]
    have hpos0 : n i0 ≠ 0 := Nat.ne_of_gt hni0_pos
    exact_mod_cast hpos0

private lemma build_Y (k C₀ L M R₀ R : ℕ) (hL1 : 1 ≤ L) (hLM : L ≤ M) (hR₀R : R₀ ≤ R)
    (hC₀_bd : ∀ n j, |wZ ctx n j| ≤ (C₀ : ℤ) * (n : ℤ))
    (m : Fin (k + 1) → ℕ) (hm_mem : ∀ i, m i ∈ Set.Icc M R₀)
    (hm_li : LinearIndependent ℚ (fun i => w ctx (m i))) :
    let Y : Fin k → (Fin (ctx.s + 1) → ℤ) := fun i j =>
      (m i.succ : ℤ) * wZ ctx (m 0) j - (m 0 : ℤ) * wZ ctx (m i.succ) j
    (∀ i, Y i (Fin.last ctx.s) = 0) ∧
      (∀ i, (fun j => (Y i j : ℚ)) ∈ spanInterval ctx L R) ∧
      LinearIndependent ℚ (fun i j => (Y i j : ℚ)) ∧
      (∀ i j, |Y i j| ≤ ((2 * C₀ * R₀ ^ 2 : ℕ) : ℤ)) := by
  intro Y
  have hm0_pos : 1 ≤ m 0 := le_trans hL1 (le_trans hLM (hm_mem 0).1)
  have hY_last : ∀ i, Y i (Fin.last ctx.s) = 0 := by
    intro i; simp only [Y, wZ, Fin.snoc_last]; ring
  have hMR₀_le : spanInterval ctx M R₀ ≤ spanInterval ctx L R := spanInterval_mono ctx hLM hR₀R
  have hY_in_V : ∀ i, (fun j => (Y i j : ℚ)) ∈ spanInterval ctx L R := by
    intro i
    have h0V := hMR₀_le (Submodule.subset_span ⟨m 0, hm_mem 0, rfl⟩)
    have hiV := hMR₀_le (Submodule.subset_span ⟨m i.succ, hm_mem i.succ, rfl⟩)
    have hYq : (fun j => (Y i j : ℚ)) = (m i.succ : ℚ) • w ctx (m 0) - (m 0 : ℚ) • w ctx (m i.succ) := by
      ext j; simp [Y, w]
    rw [hYq]
    exact (spanInterval ctx L R).sub_mem ((spanInterval ctx L R).smul_mem _ h0V)
      ((spanInterval ctx L R).smul_mem _ hiV)
  have hY_li : LinearIndependent ℚ (fun i j => (Y i j : ℚ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hsum
    let gfull : Fin (k + 1) → ℚ := Fin.cons (∑ i : Fin k, g i * (m i.succ : ℚ)) (fun i => -(m 0 : ℚ) * g i)
    have hgfull : ∑ j : Fin (k + 1), gfull j • w ctx (m j) = 0 := by
      rw [Fin.sum_univ_succ]
      ext c
      have hc := congrFun hsum c
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Pi.add_apply] at hc ⊢
      simp only [gfull, Fin.cons_zero, Fin.cons_succ]
      have heq : (∑ i : Fin k, g i * (m i.succ : ℚ)) * w ctx (m 0) c +
          ∑ i : Fin k, (-(m 0 : ℚ) * g i) * w ctx (m i.succ) c =
          ∑ i : Fin k, g i * (Y i c : ℚ) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [Y, w]
        ring
      rw [heq, hc]
    have hmg := Fintype.linearIndependent_iff.mp hm_li gfull hgfull
    intro i
    have hi := hmg i.succ
    simp only [gfull, Fin.cons_succ, neg_mul, neg_eq_zero, mul_eq_zero] at hi
    rcases hi with hm00 | hgi0
    · exfalso
      have : (m 0 : ℚ) ≠ 0 := by exact_mod_cast (by omega : m 0 ≠ 0)
      exact this hm00
    · exact hgi0
  have hY_bd : ∀ i j, |Y i j| ≤ ((2 * C₀ * R₀ ^ 2 : ℕ) : ℤ) := by
    intro i j
    have h0 := hC₀_bd (m 0) j
    have hi := hC₀_bd (m i.succ) j
    have hm0R : (m 0 : ℤ) ≤ (R₀ : ℤ) := by exact_mod_cast (hm_mem 0).2
    have hmiR : (m i.succ : ℤ) ≤ (R₀ : ℤ) := by exact_mod_cast (hm_mem i.succ).2
    have hC0Z : (0 : ℤ) ≤ (C₀ : ℤ) := Int.natCast_nonneg _
    have ha0 : |(m i.succ : ℤ) * wZ ctx (m 0) j| ≤ (C₀ : ℤ) * (R₀ : ℤ) ^ 2 := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      have := mul_le_mul hmiR (le_trans h0 (mul_le_mul_of_nonneg_left hm0R hC0Z)) (abs_nonneg _) (Int.natCast_nonneg _)
      nlinarith
    have hai : |(m 0 : ℤ) * wZ ctx (m i.succ) j| ≤ (C₀ : ℤ) * (R₀ : ℤ) ^ 2 := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      have := mul_le_mul hm0R (le_trans hi (mul_le_mul_of_nonneg_left hmiR hC0Z)) (abs_nonneg _) (Int.natCast_nonneg _)
      nlinarith
    have htri := abs_sub ((m i.succ : ℤ) * wZ ctx (m 0) j) ((m 0 : ℤ) * wZ ctx (m i.succ) j)
    push_cast
    linarith
  exact ⟨hY_last, hY_in_V, hY_li, hY_bd⟩

private lemma step_contradiction
    (k N_two C₀ C_exp E A_R A_c deg L T M R₀ R : ℕ)
    (hk1 : 1 ≤ k)
    (hC₀_bd : ∀ n j, |wZ ctx n j| ≤ (C₀ : ℤ) * (n : ℤ))
    (hdot_bd : ∀ n, N_two ≤ n → |dotU ctx (wZ ctx n)| ≤ 2 / ctx.r ^ n)
    (hN2M : N_two ≤ M) (hL1 : 1 ≤ L) (hLT : L ≤ T) (hTM : T ≤ M)
    (hMR₀ : M ≤ R₀) (hR₀R : R₀ ≤ R)
    (hM_eq : M = C_exp * T ^ 2)
    (hR₀_eq : R₀ = A_R * T ^ (2 * E))
    (hAc_eq : A_c = k * Nat.factorial k * (2 * C₀) * (2 * C₀ * A_R ^ 2) ^ (k - 1) * (4 * A_R))
    (hdeg_eq : deg = 2 + 4 * E * (k - 1) + 2 * E)
    (hC_ineq : (Pnat ctx : ℝ) ^ (2 * ctx.s * C₀) * 2 ≤ ctx.r ^ C_exp)
    (hpoly : (A_c : ℝ) * (T : ℝ) ^ deg < (2 : ℝ) ^ T)
    (hfin_LT : k + 1 ≤ Module.finrank ℚ (spanInterval ctx L T))
    (hfin_MR₀ : k + 1 ≤ Module.finrank ℚ (spanInterval ctx M R₀))
    (hdim_le : Module.finrank ℚ (spanInterval ctx L R) ≤ k + 1) : False := by
  have hrpos0 : 0 < ctx.r := lt_trans zero_lt_one ctx.hr
  have hfin_V_ge : k + 1 ≤ Module.finrank ℚ (spanInterval ctx L R) :=
    le_trans hfin_LT (finrank_spanInterval_mono ctx le_rfl (le_trans hTM (le_trans hMR₀ hR₀R)))
  have hfin_V : Module.finrank ℚ (spanInterval ctx L R) = k + 1 := by omega
  rcases extract_linIndep_from_interval ctx L T (k + 1) hfin_LT with ⟨n, hn_mem, hn_li⟩
  rcases extract_linIndep_from_interval ctx M R₀ (k + 1) hfin_MR₀ with ⟨m, hm_mem, hm_li⟩
  rcases build_z ctx k C₀ L T R hk1 hL1 (le_trans hTM (le_trans hMR₀ hR₀R)) hC₀_bd n hn_mem hn_li with
    ⟨z, hz_last, hz_ne, hz_bd, hzQ_in_V, _, hw0_in_V, hw0_last⟩
  have hliouv : ((Pnat ctx : ℝ) ^ (ctx.s * (2 * C₀ * T ^ 2)))⁻¹ ≤ |dotU ctx z| :=
    liouville_bound ctx z (2 * C₀ * T ^ 2) hz_last hz_ne hz_bd
  let Y : Fin k → (Fin (ctx.s + 1) → ℤ) := fun i j =>
    (m i.succ : ℤ) * wZ ctx (m 0) j - (m 0 : ℤ) * wZ ctx (m i.succ) j
  rcases build_Y ctx k C₀ L M R₀ R hL1 (le_trans hLT hTM) hR₀R hC₀_bd m hm_mem hm_li with
    ⟨hY_last, hY_in_V, hY_li, hY_bd⟩
  have hz_in_Y : (fun j => (z j : ℚ)) ∈ Submodule.span ℚ (Set.range fun i j => (Y i j : ℚ)) := by
    let φLast : (Fin (ctx.s + 1) → ℚ) →ₗ[ℚ] ℚ := {
      toFun := fun v => v (Fin.last ctx.s)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
    }
    let V₀ : Submodule ℚ (Fin (ctx.s + 1) → ℚ) := (spanInterval ctx L R) ⊓ LinearMap.ker φLast
    have hV₀_lt : V₀ < spanInterval ctx L R := by
      refine lt_of_le_of_ne inf_le_left fun hEq => ?_
      have hmemV : w ctx (n ⟨0, by omega⟩) ∈ spanInterval ctx L R := hw0_in_V
      rw [← hEq] at hmemV
      have hker0 : φLast (w ctx (n ⟨0, by omega⟩)) = 0 := hmemV.2
      exact hw0_last hker0
    have : FiniteDimensional ℚ ↥(spanInterval ctx L R) :=
      FiniteDimensional.finiteDimensional_submodule _
    have hV₀_fin_lt : Module.finrank ℚ V₀ < Module.finrank ℚ (spanInterval ctx L R) :=
      Submodule.finrank_lt_finrank_of_lt hV₀_lt
    have hY_span_le : Submodule.span ℚ (Set.range fun i j => (Y i j : ℚ)) ≤ V₀ := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      refine ⟨hY_in_V i, ?_⟩
      change (Y i (Fin.last ctx.s) : ℚ) = 0
      exact_mod_cast hY_last i
    have hY_fin : Module.finrank ℚ (Submodule.span ℚ (Set.range fun i j => (Y i j : ℚ))) = k := by
      rw [finrank_span_eq_card hY_li, Fintype.card_fin]
    have hEq_sub : Submodule.span ℚ (Set.range fun i j => (Y i j : ℚ)) = V₀ := by
      have : FiniteDimensional ℚ ↥V₀ := FiniteDimensional.finiteDimensional_submodule _
      exact Submodule.eq_of_le_of_finrank_le hY_span_le (by omega)
    rw [hEq_sub]
    refine ⟨hzQ_in_V, ?_⟩
    change (z (Fin.last ctx.s) : ℚ) = 0
    simp [hz_last]
  rcases cramer_integer_comb hk1 Y z (2 * C₀ * R₀ ^ 2) (2 * C₀ * T ^ 2)
    hY_last hz_last hY_li hz_in_Y hY_bd hz_bd with ⟨D, α, hD_ne, hDz, hα_bd⟩
  have hrMpos : 0 < ctx.r ^ M := pow_pos hrpos0 M
  have hdotY_bd : ∀ i : Fin k, |dotU ctx (Y i)| ≤ 4 * (R₀ : ℝ) / ctx.r ^ M := by
    intro i
    dsimp [Y]
    rw [dotU_sub_mul]
    push_cast
    have hm0N2 : N_two ≤ m 0 := le_trans hN2M (hm_mem 0).1
    have hmiN2 : N_two ≤ m i.succ := le_trans hN2M (hm_mem i.succ).1
    have hd0 := hdot_bd (m 0) hm0N2
    have hdi := hdot_bd (m i.succ) hmiN2
    have hr0_ge : ctx.r ^ M ≤ ctx.r ^ m 0 := pow_le_pow_right₀ ctx.hr.le (hm_mem 0).1
    have hri_ge : ctx.r ^ M ≤ ctx.r ^ m i.succ := pow_le_pow_right₀ ctx.hr.le (hm_mem i.succ).1
    have hd0' : |dotU ctx (wZ ctx (m 0))| ≤ 2 / ctx.r ^ M :=
      le_trans hd0 (div_le_div_of_nonneg_left (by norm_num) hrMpos hr0_ge)
    have hdi' : |dotU ctx (wZ ctx (m i.succ))| ≤ 2 / ctx.r ^ M :=
      le_trans hdi (div_le_div_of_nonneg_left (by norm_num) hrMpos hri_ge)
    have hmiR : (m i.succ : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast (hm_mem i.succ).2
    have hm0R : (m 0 : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast (hm_mem 0).2
    have h1 : |(m i.succ : ℝ) * dotU ctx (wZ ctx (m 0))| ≤ 2 * (R₀ : ℝ) / ctx.r ^ M := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hmul1 := mul_le_mul hmiR hd0' (abs_nonneg _) (Nat.cast_nonneg _)
      have heq1 : (R₀ : ℝ) * (2 / ctx.r ^ M) = 2 * (R₀ : ℝ) / ctx.r ^ M := by ring
      linarith [hmul1, heq1]
    have h2 : |(m 0 : ℝ) * dotU ctx (wZ ctx (m i.succ))| ≤ 2 * (R₀ : ℝ) / ctx.r ^ M := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hmul2 := mul_le_mul hm0R hdi' (abs_nonneg _) (Nat.cast_nonneg _)
      have heq2 : (R₀ : ℝ) * (2 / ctx.r ^ M) = 2 * (R₀ : ℝ) / ctx.r ^ M := by ring
      linarith [hmul2, heq2]
    have htri := abs_sub ((m i.succ : ℝ) * dotU ctx (wZ ctx (m 0))) ((m 0 : ℝ) * dotU ctx (wZ ctx (m i.succ)))
    have hadd : 2 * (R₀ : ℝ) / ctx.r ^ M + 2 * (R₀ : ℝ) / ctx.r ^ M = 4 * (R₀ : ℝ) / ctx.r ^ M := by ring
    linarith
  have hDz_dot : (D : ℝ) * dotU ctx z = ∑ i : Fin k, (α i : ℝ) * dotU ctx (Y i) := by
    have hlhs : (D : ℝ) * dotU ctx z = dotU ctx (fun j => D * z j) := by
      dsimp [dotU]; push_cast; simp_rw [mul_assoc, Finset.mul_sum]
    have hrhs : ∑ i : Fin k, (α i : ℝ) * dotU ctx (Y i) = dotU ctx (fun j => ∑ i : Fin k, α i * Y i j) := by
      dsimp [dotU]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      simp_rw [← mul_assoc]
      rw [Finset.sum_mul]
    rw [hlhs, hrhs]
    congr 1
    ext j
    exact hDz j
  have hD_ge1 : (1 : ℝ) ≤ |(D : ℝ)| := by exact_mod_cast Int.one_le_abs hD_ne
  have h_upper : |(D : ℝ)| * |dotU ctx z| ≤
      ((Nat.factorial k : ℝ) * ((2 * C₀ * T ^ 2 : ℕ) : ℝ) * ((2 * C₀ * R₀ ^ 2 : ℕ) : ℝ) ^ (k - 1)) *
        ((k : ℝ) * (4 * (R₀ : ℝ) / ctx.r ^ M)) := by
    rw [← abs_mul, hDz_dot]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hterm : ∀ i : Fin k, |(α i : ℝ) * dotU ctx (Y i)| ≤
        ((Nat.factorial k : ℝ) * ((2 * C₀ * T ^ 2 : ℕ) : ℝ) * ((2 * C₀ * R₀ ^ 2 : ℕ) : ℝ) ^ (k - 1)) *
          (4 * (R₀ : ℝ) / ctx.r ^ M) := by
      intro i
      rw [abs_mul]
      have hαR : |(α i : ℝ)| ≤ (Nat.factorial k : ℝ) * ((2 * C₀ * T ^ 2 : ℕ) : ℝ) *
          ((2 * C₀ * R₀ ^ 2 : ℕ) : ℝ) ^ (k - 1) := by
        exact_mod_cast hα_bd i
      exact mul_le_mul hαR (hdotY_bd i) (abs_nonneg _) (by positivity)
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) => hterm i
    refine le_trans hsum ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring_nf
    exact le_rfl
  have hPpos2 : 0 < (Pnat ctx : ℝ) := by
    have := two_le_Pnat ctx
    positivity
  have h_lower : ((Pnat ctx : ℝ) ^ (ctx.s * (2 * C₀ * T ^ 2)))⁻¹ ≤ |(D : ℝ)| * |dotU ctx z| := by
    have hmul := mul_le_mul hD_ge1 hliouv (by positivity) (abs_nonneg _)
    rwa [one_mul] at hmul
  have h_comb : ctx.r ^ M / (Pnat ctx : ℝ) ^ (2 * ctx.s * C₀ * T ^ 2) ≤
      (A_c : ℝ) * (T : ℝ) ^ deg := by
    have hPeq : ctx.s * (2 * C₀ * T ^ 2) = 2 * ctx.s * C₀ * T ^ 2 := by ring
    rw [hPeq] at h_lower
    have h1 := le_trans h_lower h_upper
    have hdiv : ((Pnat ctx : ℝ) ^ (2 * ctx.s * C₀ * T ^ 2))⁻¹ * ctx.r ^ M ≤
        ((Nat.factorial k : ℝ) * ((2 * C₀ * T ^ 2 : ℕ) : ℝ) * ((2 * C₀ * R₀ ^ 2 : ℕ) : ℝ) ^ (k - 1)) *
          ((k : ℝ) * (4 * (R₀ : ℝ))) := by
      have h1' := mul_le_mul_of_nonneg_right h1 hrMpos.le
      calc
        ((Pnat ctx : ℝ) ^ (2 * ctx.s * C₀ * T ^ 2))⁻¹ * ctx.r ^ M ≤
            ((Nat.factorial k : ℝ) * ((2 * C₀ * T ^ 2 : ℕ) : ℝ) * ((2 * C₀ * R₀ ^ 2 : ℕ) : ℝ) ^ (k - 1)) *
              ((k : ℝ) * (4 * (R₀ : ℝ) / ctx.r ^ M)) * ctx.r ^ M := h1'
        _ = _ := by field_simp [hrMpos.ne']
    have hRhsEq : ((Nat.factorial k : ℝ) * ((2 * C₀ * T ^ 2 : ℕ) : ℝ) * ((2 * C₀ * R₀ ^ 2 : ℕ) : ℝ) ^ (k - 1)) *
          ((k : ℝ) * (4 * (R₀ : ℝ))) = (A_c : ℝ) * (T : ℝ) ^ deg := by
      subst hAc_eq hdeg_eq
      have hR₀_R : (R₀ : ℝ) = (A_R : ℝ) * (T : ℝ) ^ (2 * E) := by exact_mod_cast hR₀_eq
      push_cast
      rw [hR₀_R]
      simp only [mul_pow, ← pow_mul]
      have hpow_comb : (T : ℝ) ^ (2 + 4 * E * (k - 1) + 2 * E) =
          (T : ℝ) ^ 2 * (T : ℝ) ^ (2 * E * 2 * (k - 1)) * (T : ℝ) ^ (2 * E) := by
        rw [← pow_add, ← pow_add]
        congr 1
        ring
      rw [hpow_comb]
      ring
    rw [← hRhsEq]
    simpa only [div_eq_mul_inv, mul_comm] using hdiv
  have h_exp : (2 : ℝ) ^ T ≤ ctx.r ^ M / (Pnat ctx : ℝ) ^ (2 * ctx.s * C₀ * T ^ 2) := by
    have hPpow_pos : (0 : ℝ) < (Pnat ctx : ℝ) ^ (2 * ctx.s * C₀ * T ^ 2) := by positivity
    rw [le_div_iff₀ hPpow_pos]
    have hbase_pow : ((Pnat ctx : ℝ) ^ (2 * ctx.s * C₀) * 2) ^ (T ^ 2) ≤ (ctx.r ^ C_exp) ^ (T ^ 2) :=
      pow_le_pow_left₀ (by positivity) hC_ineq (T ^ 2)
    have h2le : (2 : ℝ) ^ T ≤ (2 : ℝ) ^ (T ^ 2) :=
      pow_le_pow_right₀ (by norm_num) (by nlinarith : T ≤ T ^ 2)
    have hlhs : (2 : ℝ) ^ T * (Pnat ctx : ℝ) ^ (2 * ctx.s * C₀ * T ^ 2) ≤
        ((Pnat ctx : ℝ) ^ (2 * ctx.s * C₀) * 2) ^ (T ^ 2) := by
      rw [mul_pow, ← pow_mul]
      have := mul_le_mul_of_nonneg_right h2le (by positivity : 0 ≤ (Pnat ctx : ℝ) ^ (2 * ctx.s * C₀ * T ^ 2))
      linarith
    have hrhs : (ctx.r ^ C_exp) ^ (T ^ 2) = ctx.r ^ M := by
      rw [hM_eq, ← pow_mul]
    linarith [hlhs, hbase_pow, hrhs]
  linarith

private lemma finrank_spanInterval_gt (N_two N_base C₀ : ℕ)
    (hNbase : max N_two 2 ≤ N_base)
    (hC₀_bd : ∀ n j, |wZ ctx n j| ≤ (C₀ : ℤ) * (n : ℤ))
    (hdot_bd : ∀ n, N_two ≤ n → |dotU ctx (wZ ctx n)| ≤ 2 / ctx.r ^ n)
    (hconsec : ∀ m, N_base ≤ m → LinearIndependent ℚ ![w ctx m, w ctx (m + 1)]) :
    ∀ d : ℕ, 1 ≤ d → d ≤ ctx.s + 1 →
      ∃ E K L₀ : ℕ, 1 ≤ E ∧ 1 ≤ K ∧ N_base ≤ L₀ ∧
        ∀ L R : ℕ, L₀ ≤ L → K * L ^ E ≤ R → d < Module.finrank ℚ (spanInterval ctx L R) := by
  intro d hd1 hd_le
  induction d with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨1, 2, N_base, le_rfl, by omega, le_rfl, fun L R hL hR => ?_⟩
      have hLbase : N_base ≤ L := hL
      have hL_le_R : L ≤ R := by nlinarith [pow_one L]
      have hL1_le_R : L + 1 ≤ R := by
        have : 2 * L ≤ R := by simpa [pow_one] using hR
        omega
      let v2 : Fin 2 → ↥(spanInterval ctx L R) := ![
        ⟨w ctx L, Submodule.subset_span ⟨L, ⟨le_rfl, hL_le_R⟩, rfl⟩⟩,
        ⟨w ctx (L + 1), Submodule.subset_span ⟨L + 1, ⟨by omega, hL1_le_R⟩, rfl⟩⟩
      ]
      have hli2 : LinearIndependent ℚ v2 := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hg_amb : ∑ i : Fin 2, g i • ![w ctx L, w ctx (L + 1)] i = 0 := by
          have hg' := congrArg Subtype.val hg
          simpa [v2, Fin.sum_univ_two] using hg'
        exact Fintype.linearIndependent_iff.mp (hconsec L hLbase) g hg_amb
      have hcard := hli2.fintype_card_le_finrank
      simp only [Fintype.card_fin] at hcard
      omega
    · have hk1 : 1 ≤ k := by omega
      rcases ih hk1 (by omega) with ⟨E, K, L₀, hE, hK, hL₀, hIH⟩
      have hlim : Filter.Tendsto (fun n : ℕ => ctx.r ^ n) Filter.atTop Filter.atTop :=
        tendsto_pow_atTop_atTop_of_one_lt ctx.hr
      let baseP : ℝ := (Pnat ctx : ℝ) ^ (2 * ctx.s * C₀) * 2
      have hev := hlim.eventually (Filter.eventually_ge_atTop baseP)
      rw [Filter.eventually_atTop] at hev
      rcases hev with ⟨C_raw, hC_raw⟩
      let C_exp : ℕ := max C_raw 1
      have hC_pos : 1 ≤ C_exp := le_max_right _ _
      have hC_ineq : baseP ≤ ctx.r ^ C_exp := hC_raw C_exp (le_max_left _ _)
      let A_R : ℕ := K * C_exp ^ E
      let A_c : ℕ := k * Nat.factorial k * (2 * C₀) * (2 * C₀ * A_R ^ 2) ^ (k - 1) * (4 * A_R)
      let deg : ℕ := 2 + 4 * E * (k - 1) + 2 * E
      rcases poly_lt_two_pow A_c deg with ⟨T₀, hT₀⟩
      let E' : ℕ := 2 * E ^ 2
      let K' : ℕ := K * C_exp ^ E * K ^ (2 * E)
      let L₀' : ℕ := max L₀ (max T₀ 1)
      have hE' : 1 ≤ E' := by
        dsimp [E']
        nlinarith [Nat.one_le_pow 2 E hE]
      have hK' : 1 ≤ K' := by
        dsimp [K']
        exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by omega)
          (pow_ne_zero E (by omega))) (pow_ne_zero (2 * E) (by omega)))
      refine ⟨E', K', L₀', hE', hK', le_trans hL₀ (le_max_left _ _), fun L R hL hR => ?_⟩
      by_contra hdim_le
      push Not at hdim_le
      let T : ℕ := K * L ^ E
      let M : ℕ := C_exp * T ^ 2
      let R₀ : ℕ := K * M ^ E
      have hL_ge_L₀ : L₀ ≤ L := le_trans (le_max_left _ _) hL
      have hL_ge_T₀ : T₀ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
      have hL_ge_1 : 1 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
      have hL_le_T : L ≤ T := by
        dsimp [T]
        have : L ≤ L ^ E := Nat.le_self_pow (by omega : E ≠ 0) L
        nlinarith
      have hT_ge_T₀ : T₀ ≤ T := le_trans hL_ge_T₀ hL_le_T
      have hT_le_M : T ≤ M := by
        dsimp [M]
        have : T ≤ T ^ 2 := by nlinarith
        nlinarith
      have hM_ge_base : N_base ≤ M := le_trans (le_trans hL₀ hL_ge_L₀) (le_trans hL_le_T hT_le_M)
      have hM_ge_N2 : N_two ≤ M := le_trans (le_trans (le_max_left N_two 2) hNbase) hM_ge_base
      have hR₀_eq_T : R₀ = A_R * T ^ (2 * E) := by
        dsimp [R₀, M, A_R]
        simp only [mul_pow, ← pow_mul]
        ring
      have hR₀_eq_L : R₀ = K' * L ^ E' := by
        dsimp [R₀, M, T, K', E']
        simp only [mul_pow, ← pow_mul]
        ring
      have hR₀_le_R : R₀ ≤ R := by rw [hR₀_eq_L]; exact hR
      have hM_le_R₀ : M ≤ R₀ := by
        dsimp [R₀]
        have hM_pos : 1 ≤ M := by nlinarith
        have : M ≤ M ^ E := Nat.le_self_pow (by omega : E ≠ 0) M
        nlinarith
      have hfin_LT : k + 1 ≤ Module.finrank ℚ (spanInterval ctx L T) :=
        hIH L T hL_ge_L₀ le_rfl
      have hfin_MR₀ : k + 1 ≤ Module.finrank ℚ (spanInterval ctx M R₀) :=
        hIH M R₀ (le_trans hL_ge_L₀ (le_trans hL_le_T hT_le_M)) le_rfl
      exact step_contradiction ctx k N_two C₀ C_exp E A_R A_c deg L T M R₀ R
        hk1 hC₀_bd hdot_bd hM_ge_N2 hL_ge_1 hL_le_T hT_le_M hM_le_R₀ hR₀_le_R
        rfl hR₀_eq_T rfl rfl hC_ineq (hT₀ T hT_ge_T₀) hfin_LT hfin_MR₀ hdim_le

end Contradiction

end OMA.P_mo_342344

theorem OMA.solution : type_of% @OMA.S_mo_342344.main := by
  intro r hr hnotint hfin
  classical
  let S : Finset ℕ := hfin.toFinset
  have hA_pos : ∀ n : ℕ, 1 ≤ Nat.floor (r ^ n) := fun n =>
    (Nat.one_le_floor_iff (r ^ n)).mpr (one_le_pow₀ hr.le)
  have hS_sub : ∀ n : ℕ, (Nat.floor (r ^ n)).factorization.support ⊆ S := by
    intro n q hq
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hq
    rcases hq with ⟨hq_prime, hq_dvd, _⟩
    rw [Set.Finite.mem_toFinset]
    refine ⟨hq_prime, n, ?_⟩
    have hfloor : ⌊r ^ n⌋ = (Nat.floor (r ^ n) : ℤ) := Int.floor_eq_iff.mpr
      ⟨by exact_mod_cast Nat.floor_le (pow_nonneg (le_trans zero_le_one hr.le) n),
       by exact_mod_cast Nat.lt_floor_add_one (r ^ n)⟩
    rw [hfloor]
    exact_mod_cast hq_dvd
  have hS_nonempty : S.Nonempty := by
    by_contra hS_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hS_empty
    have hlim : Filter.Tendsto (fun n : ℕ => r ^ n) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hr
    have hev := hlim.eventually (Filter.eventually_ge_atTop (2 : ℝ))
    rw [Filter.eventually_atTop] at hev
    rcases hev with ⟨n, hn⟩
    have hfloor2 : 2 ≤ Nat.floor (r ^ n) := Nat.le_floor (hn n le_rfl)
    rcases Nat.exists_prime_and_dvd (by omega : Nat.floor (r ^ n) ≠ 1) with ⟨q, hq_prime, hq_dvd⟩
    have hq_mem : q ∈ (Nat.floor (r ^ n)).factorization.support := by
      rw [Nat.support_factorization, Nat.mem_primeFactors]
      exact ⟨hq_prime, hq_dvd, by have := hA_pos n; omega⟩
    have := hS_sub n hq_mem
    rw [hS_empty] at this
    exact Finset.notMem_empty q this
  let s : ℕ := S.card
  have hs : 1 ≤ s := Finset.card_pos.mpr hS_nonempty
  let eS : Fin s ≃ S := S.equivFin.symm
  let p : Fin s → ℕ := fun i => (eS i).val
  have hp_prime : ∀ i : Fin s, (p i).Prime := by
    intro i
    have hmem : p i ∈ S := (eS i).property
    rw [Set.Finite.mem_toFinset] at hmem
    exact hmem.1
  have hp_inj : Function.Injective p := fun i j hij =>
    eS.injective (Subtype.ext hij)
  have hprod : ∀ n : ℕ,
      Nat.floor (r ^ n) = ∏ i : Fin s, p i ^ ((Nat.floor (r ^ n)).factorization (p i)) := by
    intro n
    have hself := Nat.prod_factorization_pow_eq_self (by have := hA_pos n; omega : Nat.floor (r ^ n) ≠ 0)
    have hSprod : (Nat.floor (r ^ n)).factorization.prod (fun q k => q ^ k) =
        ∏ q ∈ S, q ^ ((Nat.floor (r ^ n)).factorization q) :=
      Finsupp.prod_of_support_subset _ (hS_sub n) (fun q k => q ^ k) (fun _ _ => pow_zero _)
    have hfin_prod : ∏ q ∈ S, q ^ ((Nat.floor (r ^ n)).factorization q) =
        ∏ i : Fin s, p i ^ ((Nat.floor (r ^ n)).factorization (p i)) := by
      rw [← Finset.prod_coe_sort S (fun q => q ^ ((Nat.floor (r ^ n)).factorization q))]
      exact (Fintype.prod_equiv eS _ _ fun i => rfl).symm
    exact hself.symm.trans (hSprod.trans hfin_prod)
  let ctx : OMA.P_mo_342344.Context := {
    r := r
    hr := hr
    hnotint := hnotint
    s := s
    hs := hs
    p := p
    hp_prime := hp_prime
    hp_inj := hp_inj
    hprod := hprod
  }
  rcases OMA.P_mo_342344.entry_bound ctx with ⟨C₀, _, hC₀_bd⟩
  rcases OMA.P_mo_342344.dotU_wZ_bound ctx with ⟨N_two, _, hdot_bd⟩
  rcases OMA.P_mo_342344.consec_linIndep ctx N_two with ⟨N_base, hNbase, hconsec⟩
  rcases OMA.P_mo_342344.finrank_spanInterval_gt ctx N_two N_base C₀ hNbase
    hC₀_bd hdot_bd hconsec (s + 1) (by omega) le_rfl with ⟨E, K, L₀, hE, hK, hL₀, hbig⟩
  have hgt := hbig L₀ (K * L₀ ^ E) le_rfl le_rfl
  have hle : Module.finrank ℚ (OMA.P_mo_342344.spanInterval ctx L₀ (K * L₀ ^ E)) ≤ s + 1 := by
    calc
      Module.finrank ℚ (OMA.P_mo_342344.spanInterval ctx L₀ (K * L₀ ^ E)) ≤
          Module.finrank ℚ (Fin (ctx.s + 1) → ℚ) := Submodule.finrank_le _
      _ = s + 1 := Module.finrank_fin_fun ℚ
  omega
