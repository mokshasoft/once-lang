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

module MAlonzo.Code.Once.LinCore.LentFold where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Sum.Base
import qualified MAlonzo.Code.Once.LinCore.Core
import qualified MAlonzo.Code.Once.LinCore.Flat
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.LentFold._.FS
d_FS_46 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_LF_134 -> () -> ()
d_FS_46 = erased
-- Once.LinCore.LentFold._.LF
d_LF_68 a0 = ()
-- Once.LinCore.LentFold._.LF∙
d_LF'8729'_70 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_LF_134 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178
d_LF'8729'_70 ~v0 = du_LF'8729'_70
du_LF'8729'_70 ::
  MAlonzo.Code.Once.LinCore.Core.T_LF_134 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178
du_LF'8729'_70 = coe MAlonzo.Code.Once.LinCore.Core.du_LF'8729'_198
-- Once.LinCore.LentFold._.LTy
d_LTy_74 a0 = ()
-- Once.LinCore.LentFold._.coh⁻¹
d_coh'8315''185'_150 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_LF_134 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 -> AgdaAny -> AgdaAny
d_coh'8315''185'_150 ~v0 = du_coh'8315''185'_150
du_coh'8315''185'_150 ::
  MAlonzo.Code.Once.LinCore.Core.T_LF_134 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 -> AgdaAny -> AgdaAny
du_coh'8315''185'_150 v0 v1 v2
  = coe MAlonzo.Code.Once.LinCore.Core.du_coh'8315''185'_482 v0 v2
-- Once.LinCore.LentFold._.shapeF
d_shapeF_408 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_LF_134 ->
  MAlonzo.Code.Once.LinCore.Core.T_LF_134
d_shapeF_408 ~v0 = du_shapeF_408
du_shapeF_408 ::
  MAlonzo.Code.Once.LinCore.Core.T_LF_134 ->
  MAlonzo.Code.Once.LinCore.Core.T_LF_134
du_shapeF_408 = coe MAlonzo.Code.Once.LinCore.Core.du_shapeF_756
-- Once.LinCore.LentFold._.⟦_⟧
d_'10214'_'10215'_442 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 -> ()
d_'10214'_'10215'_442 = erased
-- Once.LinCore.LentFold.NoMu
d_NoMu_762 a0 a1 = ()
data T_NoMu_762
  = C_nm'45'id_764 | C_nm'45'one_766 | C_nm'45'zero_768 |
    C_nm'45'b_772 | C_nm'45''8853'_778 T_NoMu_762 T_NoMu_762 |
    C_nm'45''8855'_784 T_NoMu_762 T_NoMu_762
-- Once.LinCore.LentFold.both
d_both_792 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () ->
  () ->
  () ->
  (AgdaAny -> AgdaAny -> AgdaAny) ->
  Maybe AgdaAny -> Maybe AgdaAny -> Maybe AgdaAny
d_both_792 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 = du_both_792 v4 v5 v6
du_both_792 ::
  (AgdaAny -> AgdaAny -> AgdaAny) ->
  Maybe AgdaAny -> Maybe AgdaAny -> Maybe AgdaAny
du_both_792 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v0 v3 v4)
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.LentFold.noMu?
d_noMu'63'_808 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_LF_134 -> Maybe T_NoMu_762
d_noMu'63'_808 ~v0 v1 = du_noMu'63'_808 v1
du_noMu'63'_808 ::
  MAlonzo.Code.Once.LinCore.Core.T_LF_134 -> Maybe T_NoMu_762
du_noMu'63'_808 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Core.C_Idf_136
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_nm'45'id_764)
      MAlonzo.Code.Once.LinCore.Core.C_Kone_138
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_nm'45'one_766)
      MAlonzo.Code.Once.LinCore.Core.C_Kzero_140
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_nm'45'zero_768)
      MAlonzo.Code.Once.LinCore.Core.C_Kb_142 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_nm'45'b_772)
      MAlonzo.Code.Once.LinCore.Core.C_Kμ_144 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.Core.C__'8853'f__146 v1 v2
        -> coe
             du_both_792 (coe C_nm'45''8853'_778) (coe du_noMu'63'_808 (coe v1))
             (coe du_noMu'63'_808 (coe v2))
      MAlonzo.Code.Once.LinCore.Core.C__'8855'f__148 v1 v2
        -> coe
             du_both_792 (coe C_nm'45''8855'_784) (coe du_noMu'63'_808 (coe v1))
             (coe du_noMu'63'_808 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.LentFold.shapeL
d_shapeL_824 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_LF_134 ->
  T_NoMu_762 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_shapeL_824 = erased
-- Once.LinCore.LentFold.toFS
d_toFS_852 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_LF_134 ->
  () -> T_NoMu_762 -> AgdaAny -> AgdaAny
d_toFS_852 ~v0 v1 ~v2 v3 v4 = du_toFS_852 v1 v3 v4
du_toFS_852 ::
  MAlonzo.Code.Once.LinCore.Core.T_LF_134 ->
  T_NoMu_762 -> AgdaAny -> AgdaAny
du_toFS_852 v0 v1 v2
  = case coe v1 of
      C_nm'45'id_764 -> coe v2
      C_nm'45'one_766 -> coe v2
      C_nm'45'b_772 -> coe v2
      C_nm'45''8853'_778 v5 v6
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.C__'8853'f__146 v7 v8
               -> case coe v2 of
                    MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v9
                      -> coe
                           MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
                           (coe du_toFS_852 (coe v7) (coe v5) (coe v9))
                    MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v9
                      -> coe
                           MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                           (coe du_toFS_852 (coe v8) (coe v6) (coe v9))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_nm'45''8855'_784 v5 v6
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.C__'8855'f__148 v7 v8
               -> case coe v2 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v9 v10
                      -> coe
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                           (coe du_toFS_852 (coe v7) (coe v5) (coe v9))
                           (coe du_toFS_852 (coe v8) (coe v6) (coe v10))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.LentFold.subst-⊕₁
d_subst'45''8853''8321'_896 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_subst'45''8853''8321'_896 = erased
-- Once.LinCore.LentFold.subst-⊕₂
d_subst'45''8853''8322'_914 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_subst'45''8853''8322'_914 = erased
-- Once.LinCore.LentFold.subst-⊗
d_subst'45''8855'_934 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  AgdaAny ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_subst'45''8855'_934 = erased
-- Once.LinCore.LentFold.subst-coh
d_subst'45'coh_948 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_LF_134 ->
  T_NoMu_762 ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_subst'45'coh_948 = erased
