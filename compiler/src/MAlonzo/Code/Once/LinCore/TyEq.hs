{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE EmptyDataDecls #-}
{-# LANGUAGE ExistentialQuantification #-}
{-# LANGUAGE NoMonomorphismRestriction #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}

{-# OPTIONS_GHC -Wno-overlapping-patterns #-}

module MAlonzo.Code.Once.LinCore.TyEq where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Unit
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Once.LinCore.Core
import qualified MAlonzo.Code.Once.LinCore.Flat
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.TyEq._.Gr
d_Gr_52 a0 = ()
-- Once.LinCore.TyEq._.Kd
d_Kd_58 a0 = ()
-- Once.LinCore.TyEq._.LF
d_LF_66 a0 = ()
-- Once.LinCore.TyEq._.LTy
d_LTy_72 a0 = ()
-- Once.LinCore.TyEq.Tr
d_Tr_742 a0 = ()
data T_Tr_742
  = C_lf_744 | C_nd_746 Integer T_Tr_742 T_Tr_742 T_Tr_742 T_Tr_742
-- Once.LinCore.TyEq.eqTr
d_eqTr_748 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Tr_742 -> T_Tr_742 -> Bool
d_eqTr_748 ~v0 v1 v2 = du_eqTr_748 v1 v2
du_eqTr_748 :: T_Tr_742 -> T_Tr_742 -> Bool
du_eqTr_748 v0 v1
  = case coe v0 of
      C_lf_744
        -> case coe v1 of
             C_lf_744 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
             C_nd_746 v2 v3 v4 v5 v6
               -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             _ -> MAlonzo.RTE.mazUnreachableError
      C_nd_746 v2 v3 v4 v5 v6
        -> case coe v1 of
             C_lf_744 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             C_nd_746 v7 v8 v9 v10 v11
               -> coe
                    MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                    (coe eqInt (coe v2) (coe v7))
                    (coe
                       MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                       (coe du_eqTr_748 (coe v3) (coe v8))
                       (coe
                          MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                          (coe du_eqTr_748 (coe v4) (coe v9))
                          (coe
                             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                             (coe du_eqTr_748 (coe v5) (coe v10))
                             (coe du_eqTr_748 (coe v6) (coe v11)))))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.TyEq.∧-l
d_'8743''45'l_774 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8743''45'l_774 = erased
-- Once.LinCore.TyEq.∧-r
d_'8743''45'r_780 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8743''45'r_780 = erased
-- Once.LinCore.TyEq.∧-i
d_'8743''45'i_788 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8743''45'i_788 = erased
-- Once.LinCore.TyEq.toT
d_toT_792 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
d_toT_792 ~v0 v1 ~v2 = du_toT_792 v1
du_toT_792 :: Bool -> AgdaAny
du_toT_792 v0
  = coe seq (coe v0) (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
-- Once.LinCore.TyEq.≡ᵇ-refl
d_'8801''7495''45'refl_796 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8801''7495''45'refl_796 = erased
-- Once.LinCore.TyEq.eqTr-ok
d_eqTr'45'ok_804 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Tr_742 ->
  T_Tr_742 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_eqTr'45'ok_804 = erased
-- Once.LinCore.TyEq.eqTr-refl
d_eqTr'45'refl_844 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Tr_742 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_eqTr'45'refl_844 = erased
-- Once.LinCore.TyEq.tag
d_tag_856 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> T_Tr_742
d_tag_856 ~v0 v1 = du_tag_856 v1
du_tag_856 :: Integer -> T_Tr_742
du_tag_856 v0
  = coe
      C_nd_746 (coe v0) (coe C_lf_744) (coe C_lf_744) (coe C_lf_744)
      (coe C_lf_744)
-- Once.LinCore.TyEq.tagOf
d_tagOf_860 :: T_Tr_742 -> Integer
d_tagOf_860 v0
  = case coe v0 of
      C_lf_744 -> coe (0 :: Integer)
      C_nd_746 v1 v2 v3 v4 v5 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.TyEq.encB
d_encB_864 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Flat.T_Base_46 -> T_Tr_742
d_encB_864 ~v0 v1 = du_encB_864 v1
du_encB_864 :: MAlonzo.Code.Once.LinCore.Flat.T_Base_46 -> T_Tr_742
du_encB_864 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Flat.C_int_48
        -> coe du_tag_856 (coe (0 :: Integer))
      MAlonzo.Code.Once.LinCore.Flat.C_float_50
        -> coe du_tag_856 (coe (1 :: Integer))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.TyEq.pickB
d_pickB_866 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> MAlonzo.Code.Once.LinCore.Flat.T_Base_46
d_pickB_866 ~v0 v1 = du_pickB_866 v1
du_pickB_866 :: Integer -> MAlonzo.Code.Once.LinCore.Flat.T_Base_46
du_pickB_866 v0
  = case coe v0 of
      0 -> coe MAlonzo.Code.Once.LinCore.Flat.C_int_48
      1 -> coe MAlonzo.Code.Once.LinCore.Flat.C_float_50
      _ -> coe MAlonzo.Code.Once.LinCore.Flat.C_int_48
-- Once.LinCore.TyEq.decB
d_decB_868 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Tr_742 -> MAlonzo.Code.Once.LinCore.Flat.T_Base_46
d_decB_868 ~v0 v1 = du_decB_868 v1
du_decB_868 :: T_Tr_742 -> MAlonzo.Code.Once.LinCore.Flat.T_Base_46
du_decB_868 v0 = coe du_pickB_866 (coe d_tagOf_860 (coe v0))
-- Once.LinCore.TyEq.encK
d_encK_872 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Kd_150 -> T_Tr_742
d_encK_872 ~v0 v1 = du_encK_872 v1
du_encK_872 :: MAlonzo.Code.Once.LinCore.Core.T_Kd_150 -> T_Tr_742
du_encK_872 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Core.C_once_152
        -> coe du_tag_856 (coe (0 :: Integer))
      MAlonzo.Code.Once.LinCore.Core.C_many_154
        -> coe du_tag_856 (coe (1 :: Integer))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.TyEq.pickK
d_pickK_874 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> MAlonzo.Code.Once.LinCore.Core.T_Kd_150
d_pickK_874 ~v0 v1 = du_pickK_874 v1
du_pickK_874 :: Integer -> MAlonzo.Code.Once.LinCore.Core.T_Kd_150
du_pickK_874 v0
  = case coe v0 of
      0 -> coe MAlonzo.Code.Once.LinCore.Core.C_once_152
      1 -> coe MAlonzo.Code.Once.LinCore.Core.C_many_154
      _ -> coe MAlonzo.Code.Once.LinCore.Core.C_once_152
-- Once.LinCore.TyEq.decK
d_decK_876 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Tr_742 -> MAlonzo.Code.Once.LinCore.Core.T_Kd_150
d_decK_876 ~v0 v1 = du_decK_876 v1
du_decK_876 :: T_Tr_742 -> MAlonzo.Code.Once.LinCore.Core.T_Kd_150
du_decK_876 v0 = coe du_pickK_874 (coe d_tagOf_860 (coe v0))
-- Once.LinCore.TyEq.encG
d_encG_880 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Gr_156 -> T_Tr_742
d_encG_880 ~v0 v1 = du_encG_880 v1
du_encG_880 :: MAlonzo.Code.Once.LinCore.Core.T_Gr_156 -> T_Tr_742
du_encG_880 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Core.C_act_158
        -> coe du_tag_856 (coe (0 :: Integer))
      MAlonzo.Code.Once.LinCore.Core.C_eff_160
        -> coe du_tag_856 (coe (1 :: Integer))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.TyEq.pickG
d_pickG_882 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> MAlonzo.Code.Once.LinCore.Core.T_Gr_156
d_pickG_882 ~v0 v1 = du_pickG_882 v1
du_pickG_882 :: Integer -> MAlonzo.Code.Once.LinCore.Core.T_Gr_156
du_pickG_882 v0
  = case coe v0 of
      0 -> coe MAlonzo.Code.Once.LinCore.Core.C_act_158
      1 -> coe MAlonzo.Code.Once.LinCore.Core.C_eff_160
      _ -> coe MAlonzo.Code.Once.LinCore.Core.C_act_158
-- Once.LinCore.TyEq.decG
d_decG_884 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Tr_742 -> MAlonzo.Code.Once.LinCore.Core.T_Gr_156
d_decG_884 ~v0 v1 = du_decG_884 v1
du_decG_884 :: T_Tr_742 -> MAlonzo.Code.Once.LinCore.Core.T_Gr_156
du_decG_884 v0 = coe du_pickG_882 (coe d_tagOf_860 (coe v0))
-- Once.LinCore.TyEq.encF
d_encF_888 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_LF_134 -> T_Tr_742
d_encF_888 ~v0 v1 = du_encF_888 v1
du_encF_888 :: MAlonzo.Code.Once.LinCore.Core.T_LF_134 -> T_Tr_742
du_encF_888 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Core.C_Idf_136
        -> coe du_tag_856 (coe (0 :: Integer))
      MAlonzo.Code.Once.LinCore.Core.C_Kone_138
        -> coe du_tag_856 (coe (1 :: Integer))
      MAlonzo.Code.Once.LinCore.Core.C_Kzero_140
        -> coe du_tag_856 (coe (2 :: Integer))
      MAlonzo.Code.Once.LinCore.Core.C_Kb_142 v1
        -> coe
             C_nd_746 (coe (3 :: Integer)) (coe du_encB_864 (coe v1))
             (coe C_lf_744) (coe C_lf_744) (coe C_lf_744)
      MAlonzo.Code.Once.LinCore.Core.C_Kμ_144 v1
        -> coe
             C_nd_746 (coe (4 :: Integer)) (coe du_encF_888 (coe v1))
             (coe C_lf_744) (coe C_lf_744) (coe C_lf_744)
      MAlonzo.Code.Once.LinCore.Core.C__'8853'f__146 v1 v2
        -> coe
             C_nd_746 (coe (5 :: Integer)) (coe du_encF_888 (coe v1))
             (coe du_encF_888 (coe v2)) (coe C_lf_744) (coe C_lf_744)
      MAlonzo.Code.Once.LinCore.Core.C__'8855'f__148 v1 v2
        -> coe
             C_nd_746 (coe (6 :: Integer)) (coe du_encF_888 (coe v1))
             (coe du_encF_888 (coe v2)) (coe C_lf_744) (coe C_lf_744)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.TyEq.pickF
d_pickF_902 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.T_LF_134 ->
  MAlonzo.Code.Once.LinCore.Core.T_LF_134 ->
  MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
  MAlonzo.Code.Once.LinCore.Core.T_LF_134
d_pickF_902 ~v0 v1 v2 v3 v4 = du_pickF_902 v1 v2 v3 v4
du_pickF_902 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.T_LF_134 ->
  MAlonzo.Code.Once.LinCore.Core.T_LF_134 ->
  MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
  MAlonzo.Code.Once.LinCore.Core.T_LF_134
du_pickF_902 v0 v1 v2 v3
  = case coe v0 of
      0 -> coe MAlonzo.Code.Once.LinCore.Core.C_Idf_136
      1 -> coe MAlonzo.Code.Once.LinCore.Core.C_Kone_138
      2 -> coe MAlonzo.Code.Once.LinCore.Core.C_Kzero_140
      3 -> coe MAlonzo.Code.Once.LinCore.Core.C_Kb_142 (coe v3)
      4 -> coe MAlonzo.Code.Once.LinCore.Core.C_Kμ_144 (coe v1)
      5 -> coe
             MAlonzo.Code.Once.LinCore.Core.C__'8853'f__146 (coe v1) (coe v2)
      6 -> coe
             MAlonzo.Code.Once.LinCore.Core.C__'8855'f__148 (coe v1) (coe v2)
      _ -> coe MAlonzo.Code.Once.LinCore.Core.C_Idf_136
-- Once.LinCore.TyEq.decF
d_decF_952 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Tr_742 -> MAlonzo.Code.Once.LinCore.Core.T_LF_134
d_decF_952 ~v0 v1 = du_decF_952 v1
du_decF_952 :: T_Tr_742 -> MAlonzo.Code.Once.LinCore.Core.T_LF_134
du_decF_952 v0
  = case coe v0 of
      C_lf_744 -> coe MAlonzo.Code.Once.LinCore.Core.C_Idf_136
      C_nd_746 v1 v2 v3 v4 v5
        -> coe
             du_pickF_902 (coe v1) (coe du_decF_952 (coe v2))
             (coe du_decF_952 (coe v3)) (coe du_decB_868 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.TyEq.enc
d_enc_960 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 -> T_Tr_742
d_enc_960 ~v0 v1 = du_enc_960 v1
du_enc_960 :: MAlonzo.Code.Once.LinCore.Core.T_LTy_178 -> T_Tr_742
du_enc_960 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Core.C_One_180
        -> coe du_tag_856 (coe (0 :: Integer))
      MAlonzo.Code.Once.LinCore.Core.C_Zero_182
        -> coe du_tag_856 (coe (1 :: Integer))
      MAlonzo.Code.Once.LinCore.Core.C__'8855't__184 v1 v2
        -> coe
             C_nd_746 (coe (2 :: Integer)) (coe du_enc_960 (coe v1))
             (coe du_enc_960 (coe v2)) (coe C_lf_744) (coe C_lf_744)
      MAlonzo.Code.Once.LinCore.Core.C__'8853't__186 v1 v2
        -> coe
             C_nd_746 (coe (3 :: Integer)) (coe du_enc_960 (coe v1))
             (coe du_enc_960 (coe v2)) (coe C_lf_744) (coe C_lf_744)
      MAlonzo.Code.Once.LinCore.Core.C_Ct_188 v1 v2
        -> coe
             C_nd_746 (coe (4 :: Integer)) (coe du_tag_856 (coe v1))
             (coe du_enc_960 (coe v2)) (coe C_lf_744) (coe C_lf_744)
      MAlonzo.Code.Once.LinCore.Core.C_Fn_190 v1 v2 v3 v4
        -> coe
             C_nd_746 (coe (5 :: Integer)) (coe du_encK_872 (coe v1))
             (coe du_encG_880 (coe v2)) (coe du_enc_960 (coe v3))
             (coe du_enc_960 (coe v4))
      MAlonzo.Code.Once.LinCore.Core.C_Nu_192 v1
        -> coe
             C_nd_746 (coe (6 :: Integer)) (coe du_encF_888 (coe v1))
             (coe C_lf_744) (coe C_lf_744) (coe C_lf_744)
      MAlonzo.Code.Once.LinCore.Core.C_μt_194 v1
        -> coe
             C_nd_746 (coe (7 :: Integer)) (coe du_encF_888 (coe v1))
             (coe C_lf_744) (coe C_lf_744) (coe C_lf_744)
      MAlonzo.Code.Once.LinCore.Core.C_Bt_196 v1
        -> coe
             C_nd_746 (coe (8 :: Integer)) (coe du_encB_864 (coe v1))
             (coe C_lf_744) (coe C_lf_744) (coe C_lf_744)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.TyEq.Kids
d_Kids_988 a0 = ()
data T_Kids_988
  = C_kids_1026 MAlonzo.Code.Once.LinCore.Core.T_LTy_178
                MAlonzo.Code.Once.LinCore.Core.T_LTy_178
                MAlonzo.Code.Once.LinCore.Core.T_LTy_178
                MAlonzo.Code.Once.LinCore.Core.T_LTy_178
                MAlonzo.Code.Once.LinCore.Core.T_LF_134
                MAlonzo.Code.Once.LinCore.Flat.T_Base_46
                MAlonzo.Code.Once.LinCore.Core.T_Kd_150
                MAlonzo.Code.Once.LinCore.Core.T_Gr_156 Integer
-- Once.LinCore.TyEq.Kids.t₁
d_t'8321'_1008 ::
  T_Kids_988 -> MAlonzo.Code.Once.LinCore.Core.T_LTy_178
d_t'8321'_1008 v0
  = case coe v0 of
      C_kids_1026 v1 v2 v3 v4 v5 v6 v7 v8 v9 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.TyEq.Kids.t₂
d_t'8322'_1010 ::
  T_Kids_988 -> MAlonzo.Code.Once.LinCore.Core.T_LTy_178
d_t'8322'_1010 v0
  = case coe v0 of
      C_kids_1026 v1 v2 v3 v4 v5 v6 v7 v8 v9 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.TyEq.Kids.t₃
d_t'8323'_1012 ::
  T_Kids_988 -> MAlonzo.Code.Once.LinCore.Core.T_LTy_178
d_t'8323'_1012 v0
  = case coe v0 of
      C_kids_1026 v1 v2 v3 v4 v5 v6 v7 v8 v9 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.TyEq.Kids.t₄
d_t'8324'_1014 ::
  T_Kids_988 -> MAlonzo.Code.Once.LinCore.Core.T_LTy_178
d_t'8324'_1014 v0
  = case coe v0 of
      C_kids_1026 v1 v2 v3 v4 v5 v6 v7 v8 v9 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.TyEq.Kids.f₁
d_f'8321'_1016 ::
  T_Kids_988 -> MAlonzo.Code.Once.LinCore.Core.T_LF_134
d_f'8321'_1016 v0
  = case coe v0 of
      C_kids_1026 v1 v2 v3 v4 v5 v6 v7 v8 v9 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.TyEq.Kids.b₁
d_b'8321'_1018 ::
  T_Kids_988 -> MAlonzo.Code.Once.LinCore.Flat.T_Base_46
d_b'8321'_1018 v0
  = case coe v0 of
      C_kids_1026 v1 v2 v3 v4 v5 v6 v7 v8 v9 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.TyEq.Kids.k₁
d_k'8321'_1020 ::
  T_Kids_988 -> MAlonzo.Code.Once.LinCore.Core.T_Kd_150
d_k'8321'_1020 v0
  = case coe v0 of
      C_kids_1026 v1 v2 v3 v4 v5 v6 v7 v8 v9 -> coe v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.TyEq.Kids.g₂
d_g'8322'_1022 ::
  T_Kids_988 -> MAlonzo.Code.Once.LinCore.Core.T_Gr_156
d_g'8322'_1022 v0
  = case coe v0 of
      C_kids_1026 v1 v2 v3 v4 v5 v6 v7 v8 v9 -> coe v8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.TyEq.Kids.l₁
d_l'8321'_1024 :: T_Kids_988 -> Integer
d_l'8321'_1024 v0
  = case coe v0 of
      C_kids_1026 v1 v2 v3 v4 v5 v6 v7 v8 v9 -> coe v9
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.TyEq.pickT
d_pickT_1028 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> T_Kids_988 -> MAlonzo.Code.Once.LinCore.Core.T_LTy_178
d_pickT_1028 ~v0 v1 v2 = du_pickT_1028 v1 v2
du_pickT_1028 ::
  Integer -> T_Kids_988 -> MAlonzo.Code.Once.LinCore.Core.T_LTy_178
du_pickT_1028 v0 v1
  = case coe v0 of
      0 -> coe MAlonzo.Code.Once.LinCore.Core.C_One_180
      1 -> coe MAlonzo.Code.Once.LinCore.Core.C_Zero_182
      2 -> coe
             MAlonzo.Code.Once.LinCore.Core.C__'8855't__184
             (coe d_t'8321'_1008 (coe v1)) (coe d_t'8322'_1010 (coe v1))
      3 -> coe
             MAlonzo.Code.Once.LinCore.Core.C__'8853't__186
             (coe d_t'8321'_1008 (coe v1)) (coe d_t'8322'_1010 (coe v1))
      4 -> coe
             MAlonzo.Code.Once.LinCore.Core.C_Ct_188
             (coe d_l'8321'_1024 (coe v1)) (coe d_t'8322'_1010 (coe v1))
      5 -> coe
             MAlonzo.Code.Once.LinCore.Core.C_Fn_190
             (coe d_k'8321'_1020 (coe v1)) (coe d_g'8322'_1022 (coe v1))
             (coe d_t'8323'_1012 (coe v1)) (coe d_t'8324'_1014 (coe v1))
      6 -> coe
             MAlonzo.Code.Once.LinCore.Core.C_Nu_192
             (coe d_f'8321'_1016 (coe v1))
      7 -> coe
             MAlonzo.Code.Once.LinCore.Core.C_μt_194
             (coe d_f'8321'_1016 (coe v1))
      8 -> coe
             MAlonzo.Code.Once.LinCore.Core.C_Bt_196
             (coe d_b'8321'_1018 (coe v1))
      _ -> coe MAlonzo.Code.Once.LinCore.Core.C_One_180
-- Once.LinCore.TyEq.dec
d_dec_1050 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Tr_742 -> MAlonzo.Code.Once.LinCore.Core.T_LTy_178
d_dec_1050 ~v0 v1 = du_dec_1050 v1
du_dec_1050 :: T_Tr_742 -> MAlonzo.Code.Once.LinCore.Core.T_LTy_178
du_dec_1050 v0
  = case coe v0 of
      C_lf_744 -> coe MAlonzo.Code.Once.LinCore.Core.C_One_180
      C_nd_746 v1 v2 v3 v4 v5
        -> coe
             du_pickT_1028 (coe v1)
             (coe
                C_kids_1026 (coe du_dec_1050 (coe v2)) (coe du_dec_1050 (coe v3))
                (coe du_dec_1050 (coe v4)) (coe du_dec_1050 (coe v5))
                (coe du_decF_952 (coe v2)) (coe du_decB_868 (coe v2))
                (coe du_decK_876 (coe v2)) (coe du_decG_884 (coe v3))
                (coe d_tagOf_860 (coe v2)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.TyEq.decB-enc
d_decB'45'enc_1064 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_decB'45'enc_1064 = erased
-- Once.LinCore.TyEq.decK-enc
d_decK'45'enc_1068 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Kd_150 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_decK'45'enc_1068 = erased
-- Once.LinCore.TyEq.decG-enc
d_decG'45'enc_1072 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Gr_156 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_decG'45'enc_1072 = erased
-- Once.LinCore.TyEq.decF-enc
d_decF'45'enc_1076 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_LF_134 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_decF'45'enc_1076 = erased
-- Once.LinCore.TyEq.dec-enc
d_dec'45'enc_1092 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_dec'45'enc_1092 = erased
-- Once.LinCore.TyEq.eqT
d_eqT_1124 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 -> Bool
d_eqT_1124 ~v0 v1 v2 = du_eqT_1124 v1 v2
du_eqT_1124 ::
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 -> Bool
du_eqT_1124 v0 v1
  = coe
      du_eqTr_748 (coe du_enc_960 (coe v0)) (coe du_enc_960 (coe v1))
-- Once.LinCore.TyEq.eqT-ok
d_eqT'45'ok_1134 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_eqT'45'ok_1134 = erased
-- Once.LinCore.TyEq.eqT-refl
d_eqT'45'refl_1144 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_eqT'45'refl_1144 = erased
