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

module MAlonzo.Code.Once.LinCore.Core.TypeEquality where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Unit
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.Core.TypeEquality._.Gr
d_Gr_54 a0 = ()
-- Once.LinCore.Core.TypeEquality._.Kd
d_Kd_62 a0 = ()
-- Once.LinCore.Core.TypeEquality._.LF
d_LF_70 a0 = ()
-- Once.LinCore.Core.TypeEquality._.LTy
d_LTy_76 a0 = ()
-- Once.LinCore.Core.TypeEquality.Tr
d_Tr_774 a0 = ()
data T_Tr_774
  = C_lf_776 | C_nd_778 Integer T_Tr_774 T_Tr_774 T_Tr_774 T_Tr_774
-- Once.LinCore.Core.TypeEquality.eqTr
d_eqTr_780 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Tr_774 -> T_Tr_774 -> Bool
d_eqTr_780 ~v0 v1 v2 = du_eqTr_780 v1 v2
du_eqTr_780 :: T_Tr_774 -> T_Tr_774 -> Bool
du_eqTr_780 v0 v1
  = case coe v0 of
      C_lf_776
        -> case coe v1 of
             C_lf_776 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
             C_nd_778 v2 v3 v4 v5 v6
               -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             _ -> MAlonzo.RTE.mazUnreachableError
      C_nd_778 v2 v3 v4 v5 v6
        -> case coe v1 of
             C_lf_776 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             C_nd_778 v7 v8 v9 v10 v11
               -> coe
                    MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                    (coe eqInt (coe v2) (coe v7))
                    (coe
                       MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                       (coe du_eqTr_780 (coe v3) (coe v8))
                       (coe
                          MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                          (coe du_eqTr_780 (coe v4) (coe v9))
                          (coe
                             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                             (coe du_eqTr_780 (coe v5) (coe v10))
                             (coe du_eqTr_780 (coe v6) (coe v11)))))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.TypeEquality.∧-l
d_'8743''45'l_806 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8743''45'l_806 = erased
-- Once.LinCore.Core.TypeEquality.∧-r
d_'8743''45'r_812 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8743''45'r_812 = erased
-- Once.LinCore.Core.TypeEquality.∧-i
d_'8743''45'i_820 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8743''45'i_820 = erased
-- Once.LinCore.Core.TypeEquality.toT
d_toT_824 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
d_toT_824 ~v0 v1 ~v2 = du_toT_824 v1
du_toT_824 :: Bool -> AgdaAny
du_toT_824 v0
  = coe seq (coe v0) (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
-- Once.LinCore.Core.TypeEquality.≡ᵇ-refl
d_'8801''7495''45'refl_828 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8801''7495''45'refl_828 = erased
-- Once.LinCore.Core.TypeEquality.eqTr-ok
d_eqTr'45'ok_836 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Tr_774 ->
  T_Tr_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_eqTr'45'ok_836 = erased
-- Once.LinCore.Core.TypeEquality.eqTr-refl
d_eqTr'45'refl_876 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Tr_774 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_eqTr'45'refl_876 = erased
-- Once.LinCore.Core.TypeEquality.tag
d_tag_888 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> T_Tr_774
d_tag_888 ~v0 v1 = du_tag_888 v1
du_tag_888 :: Integer -> T_Tr_774
du_tag_888 v0
  = coe
      C_nd_778 (coe v0) (coe C_lf_776) (coe C_lf_776) (coe C_lf_776)
      (coe C_lf_776)
-- Once.LinCore.Core.TypeEquality.tagOf
d_tagOf_892 :: T_Tr_774 -> Integer
d_tagOf_892 v0
  = case coe v0 of
      C_lf_776 -> coe (0 :: Integer)
      C_nd_778 v1 v2 v3 v4 v5 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.TypeEquality.encB
d_encB_896 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> T_Tr_774
d_encB_896 ~v0 v1 = du_encB_896 v1
du_encB_896 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> T_Tr_774
du_encB_896 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50
        -> coe du_tag_888 (coe (0 :: Integer))
      MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_float_52
        -> coe du_tag_888 (coe (1 :: Integer))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.TypeEquality.pickB
d_pickB_898 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48
d_pickB_898 ~v0 v1 = du_pickB_898 v1
du_pickB_898 ::
  Integer -> MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48
du_pickB_898 v0
  = case coe v0 of
      0 -> coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50
      1 -> coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_float_52
      _ -> coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50
-- Once.LinCore.Core.TypeEquality.decB
d_decB_900 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Tr_774 -> MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48
d_decB_900 ~v0 v1 = du_decB_900 v1
du_decB_900 ::
  T_Tr_774 -> MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48
du_decB_900 v0 = coe du_pickB_898 (coe d_tagOf_892 (coe v0))
-- Once.LinCore.Core.TypeEquality.encK
d_encK_904 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Kd_152 -> T_Tr_774
d_encK_904 ~v0 v1 = du_encK_904 v1
du_encK_904 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Kd_152 -> T_Tr_774
du_encK_904 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_once_154
        -> coe du_tag_888 (coe (0 :: Integer))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_many_156
        -> coe du_tag_888 (coe (1 :: Integer))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.TypeEquality.pickK
d_pickK_906 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Kd_152
d_pickK_906 ~v0 v1 = du_pickK_906 v1
du_pickK_906 ::
  Integer -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Kd_152
du_pickK_906 v0
  = case coe v0 of
      0 -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_once_154
      1 -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_many_156
      _ -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_once_154
-- Once.LinCore.Core.TypeEquality.decK
d_decK_908 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Tr_774 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Kd_152
d_decK_908 ~v0 v1 = du_decK_908 v1
du_decK_908 ::
  T_Tr_774 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Kd_152
du_decK_908 v0 = coe du_pickK_906 (coe d_tagOf_892 (coe v0))
-- Once.LinCore.Core.TypeEquality.encG
d_encG_912 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 -> T_Tr_774
d_encG_912 ~v0 v1 = du_encG_912 v1
du_encG_912 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 -> T_Tr_774
du_encG_912 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_act_160
        -> coe du_tag_888 (coe (0 :: Integer))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_eff_162
        -> coe du_tag_888 (coe (1 :: Integer))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.TypeEquality.pickG
d_pickG_914 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158
d_pickG_914 ~v0 v1 = du_pickG_914 v1
du_pickG_914 ::
  Integer -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158
du_pickG_914 v0
  = case coe v0 of
      0 -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_act_160
      1 -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_eff_162
      _ -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_act_160
-- Once.LinCore.Core.TypeEquality.decG
d_decG_916 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Tr_774 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158
d_decG_916 ~v0 v1 = du_decG_916 v1
du_decG_916 ::
  T_Tr_774 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158
du_decG_916 v0 = coe du_pickG_914 (coe d_tagOf_892 (coe v0))
-- Once.LinCore.Core.TypeEquality.encF
d_encF_920 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> T_Tr_774
d_encF_920 ~v0 v1 = du_encF_920 v1
du_encF_920 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> T_Tr_774
du_encF_920 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138
        -> coe du_tag_888 (coe (0 :: Integer))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
        -> coe du_tag_888 (coe (1 :: Integer))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kzero_142
        -> coe du_tag_888 (coe (2 :: Integer))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v1
        -> coe
             C_nd_778 (coe (3 :: Integer)) (coe du_encB_896 (coe v1))
             (coe C_lf_776) (coe C_lf_776) (coe C_lf_776)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kμ_146 v1
        -> coe
             C_nd_778 (coe (4 :: Integer)) (coe du_encF_920 (coe v1))
             (coe C_lf_776) (coe C_lf_776) (coe C_lf_776)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v1 v2
        -> coe
             C_nd_778 (coe (5 :: Integer)) (coe du_encF_920 (coe v1))
             (coe du_encF_920 (coe v2)) (coe C_lf_776) (coe C_lf_776)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v1 v2
        -> coe
             C_nd_778 (coe (6 :: Integer)) (coe du_encF_920 (coe v1))
             (coe du_encF_920 (coe v2)) (coe C_lf_776) (coe C_lf_776)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.TypeEquality.pickF
d_pickF_934 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_pickF_934 ~v0 v1 v2 v3 v4 = du_pickF_934 v1 v2 v3 v4
du_pickF_934 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_pickF_934 v0 v1 v2 v3
  = case coe v0 of
      0 -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138
      1 -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
      2 -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kzero_142
      3 -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 (coe v3)
      4 -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kμ_146 (coe v1)
      5 -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 (coe v1)
             (coe v2)
      6 -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 (coe v1)
             (coe v2)
      _ -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138
-- Once.LinCore.Core.TypeEquality.decF
d_decF_984 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Tr_774 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_decF_984 ~v0 v1 = du_decF_984 v1
du_decF_984 ::
  T_Tr_774 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_decF_984 v0
  = case coe v0 of
      C_lf_776 -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138
      C_nd_778 v1 v2 v3 v4 v5
        -> coe
             du_pickF_934 (coe v1) (coe du_decF_984 (coe v2))
             (coe du_decF_984 (coe v3)) (coe du_decB_900 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.TypeEquality.enc
d_enc_992 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> T_Tr_774
d_enc_992 ~v0 v1 = du_enc_992 v1
du_enc_992 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> T_Tr_774
du_enc_992 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182
        -> coe du_tag_888 (coe (0 :: Integer))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Zero_184
        -> coe du_tag_888 (coe (1 :: Integer))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v1 v2
        -> coe
             C_nd_778 (coe (2 :: Integer)) (coe du_enc_992 (coe v1))
             (coe du_enc_992 (coe v2)) (coe C_lf_776) (coe C_lf_776)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v1 v2
        -> coe
             C_nd_778 (coe (3 :: Integer)) (coe du_enc_992 (coe v1))
             (coe du_enc_992 (coe v2)) (coe C_lf_776) (coe C_lf_776)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Ct_190 v1 v2
        -> coe
             C_nd_778 (coe (4 :: Integer)) (coe du_tag_888 (coe v1))
             (coe du_enc_992 (coe v2)) (coe C_lf_776) (coe C_lf_776)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v1 v2 v3 v4
        -> coe
             C_nd_778 (coe (5 :: Integer)) (coe du_encK_904 (coe v1))
             (coe du_encG_912 (coe v2)) (coe du_enc_992 (coe v3))
             (coe du_enc_992 (coe v4))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Nu_194 v1
        -> coe
             C_nd_778 (coe (6 :: Integer)) (coe du_encF_920 (coe v1))
             (coe C_lf_776) (coe C_lf_776) (coe C_lf_776)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v1
        -> coe
             C_nd_778 (coe (7 :: Integer)) (coe du_encF_920 (coe v1))
             (coe C_lf_776) (coe C_lf_776) (coe C_lf_776)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 v1
        -> coe
             C_nd_778 (coe (8 :: Integer)) (coe du_encB_896 (coe v1))
             (coe C_lf_776) (coe C_lf_776) (coe C_lf_776)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.TypeEquality.Kids
d_Kids_1020 a0 = ()
data T_Kids_1020
  = C_kids_1058 MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
                MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
                MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
                MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
                MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
                MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48
                MAlonzo.Code.Once.LinCore.Core.Syntax.T_Kd_152
                MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 Integer
-- Once.LinCore.Core.TypeEquality.Kids.t₁
d_t'8321'_1040 ::
  T_Kids_1020 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_t'8321'_1040 v0
  = case coe v0 of
      C_kids_1058 v1 v2 v3 v4 v5 v6 v7 v8 v9 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.TypeEquality.Kids.t₂
d_t'8322'_1042 ::
  T_Kids_1020 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_t'8322'_1042 v0
  = case coe v0 of
      C_kids_1058 v1 v2 v3 v4 v5 v6 v7 v8 v9 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.TypeEquality.Kids.t₃
d_t'8323'_1044 ::
  T_Kids_1020 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_t'8323'_1044 v0
  = case coe v0 of
      C_kids_1058 v1 v2 v3 v4 v5 v6 v7 v8 v9 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.TypeEquality.Kids.t₄
d_t'8324'_1046 ::
  T_Kids_1020 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_t'8324'_1046 v0
  = case coe v0 of
      C_kids_1058 v1 v2 v3 v4 v5 v6 v7 v8 v9 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.TypeEquality.Kids.f₁
d_f'8321'_1048 ::
  T_Kids_1020 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_f'8321'_1048 v0
  = case coe v0 of
      C_kids_1058 v1 v2 v3 v4 v5 v6 v7 v8 v9 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.TypeEquality.Kids.b₁
d_b'8321'_1050 ::
  T_Kids_1020 -> MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48
d_b'8321'_1050 v0
  = case coe v0 of
      C_kids_1058 v1 v2 v3 v4 v5 v6 v7 v8 v9 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.TypeEquality.Kids.k₁
d_k'8321'_1052 ::
  T_Kids_1020 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Kd_152
d_k'8321'_1052 v0
  = case coe v0 of
      C_kids_1058 v1 v2 v3 v4 v5 v6 v7 v8 v9 -> coe v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.TypeEquality.Kids.g₂
d_g'8322'_1054 ::
  T_Kids_1020 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158
d_g'8322'_1054 v0
  = case coe v0 of
      C_kids_1058 v1 v2 v3 v4 v5 v6 v7 v8 v9 -> coe v8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.TypeEquality.Kids.l₁
d_l'8321'_1056 :: T_Kids_1020 -> Integer
d_l'8321'_1056 v0
  = case coe v0 of
      C_kids_1058 v1 v2 v3 v4 v5 v6 v7 v8 v9 -> coe v9
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.TypeEquality.pickT
d_pickT_1060 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  T_Kids_1020 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_pickT_1060 ~v0 v1 v2 = du_pickT_1060 v1 v2
du_pickT_1060 ::
  Integer ->
  T_Kids_1020 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_pickT_1060 v0 v1
  = case coe v0 of
      0 -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182
      1 -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Zero_184
      2 -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
             (coe d_t'8321'_1040 (coe v1)) (coe d_t'8322'_1042 (coe v1))
      3 -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
             (coe d_t'8321'_1040 (coe v1)) (coe d_t'8322'_1042 (coe v1))
      4 -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Ct_190
             (coe d_l'8321'_1056 (coe v1)) (coe d_t'8322'_1042 (coe v1))
      5 -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192
             (coe d_k'8321'_1052 (coe v1)) (coe d_g'8322'_1054 (coe v1))
             (coe d_t'8323'_1044 (coe v1)) (coe d_t'8324'_1046 (coe v1))
      6 -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Nu_194
             (coe d_f'8321'_1048 (coe v1))
      7 -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
             (coe d_f'8321'_1048 (coe v1))
      8 -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
             (coe d_b'8321'_1050 (coe v1))
      _ -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182
-- Once.LinCore.Core.TypeEquality.dec
d_dec_1082 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Tr_774 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_dec_1082 ~v0 v1 = du_dec_1082 v1
du_dec_1082 ::
  T_Tr_774 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_dec_1082 v0
  = case coe v0 of
      C_lf_776 -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182
      C_nd_778 v1 v2 v3 v4 v5
        -> coe
             du_pickT_1060 (coe v1)
             (coe
                C_kids_1058 (coe du_dec_1082 (coe v2)) (coe du_dec_1082 (coe v3))
                (coe du_dec_1082 (coe v4)) (coe du_dec_1082 (coe v5))
                (coe du_decF_984 (coe v2)) (coe du_decB_900 (coe v2))
                (coe du_decK_908 (coe v2)) (coe du_decG_916 (coe v3))
                (coe d_tagOf_892 (coe v2)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.TypeEquality.decB-enc
d_decB'45'enc_1096 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_decB'45'enc_1096 = erased
-- Once.LinCore.Core.TypeEquality.decK-enc
d_decK'45'enc_1100 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Kd_152 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_decK'45'enc_1100 = erased
-- Once.LinCore.Core.TypeEquality.decG-enc
d_decG'45'enc_1104 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_decG'45'enc_1104 = erased
-- Once.LinCore.Core.TypeEquality.decF-enc
d_decF'45'enc_1108 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_decF'45'enc_1108 = erased
-- Once.LinCore.Core.TypeEquality.dec-enc
d_dec'45'enc_1124 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_dec'45'enc_1124 = erased
-- Once.LinCore.Core.TypeEquality.eqT
d_eqT_1156 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_eqT_1156 ~v0 v1 v2 = du_eqT_1156 v1 v2
du_eqT_1156 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
du_eqT_1156 v0 v1
  = coe
      du_eqTr_780 (coe du_enc_992 (coe v0)) (coe du_enc_992 (coe v1))
-- Once.LinCore.Core.TypeEquality.eqT-ok
d_eqT'45'ok_1166 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_eqT'45'ok_1166 = erased
-- Once.LinCore.Core.TypeEquality.eqT-refl
d_eqT'45'refl_1176 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_eqT'45'refl_1176 = erased
