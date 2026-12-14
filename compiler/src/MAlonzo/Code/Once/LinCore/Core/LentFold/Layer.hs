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

module MAlonzo.Code.Once.LinCore.Core.LentFold.Layer where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Sum.Base
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.Core.LentFold.Layer._.FS
d_FS_50 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> () -> ()
d_FS_50 = erased
-- Once.LinCore.Core.LentFold.Layer._.LF
d_LF_72 a0 = ()
-- Once.LinCore.Core.LentFold.Layer._.LF∙
d_LF'8729'_74 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_LF'8729'_74 ~v0 = du_LF'8729'_74
du_LF'8729'_74 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_LF'8729'_74
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
-- Once.LinCore.Core.LentFold.Layer._.LTy
d_LTy_78 a0 = ()
-- Once.LinCore.Core.LentFold.Layer._.coh⁻¹
d_coh'8315''185'_154 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  AgdaAny -> AgdaAny
d_coh'8315''185'_154 ~v0 = du_coh'8315''185'_154
du_coh'8315''185'_154 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  AgdaAny -> AgdaAny
du_coh'8315''185'_154 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.Core.Syntax.du_coh'8315''185'_484 v0 v2
-- Once.LinCore.Core.LentFold.Layer._.shapeF
d_shapeF_408 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_shapeF_408 ~v0 = du_shapeF_408
du_shapeF_408 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_shapeF_408
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
-- Once.LinCore.Core.LentFold.Layer._.⟦_⟧
d_'10214'_'10215'_442 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> ()
d_'10214'_'10215'_442 = erased
-- Once.LinCore.Core.LentFold.Layer.NoMu
d_NoMu_764 a0 a1 = ()
data T_NoMu_764
  = C_nm'45'id_766 | C_nm'45'one_768 | C_nm'45'zero_770 |
    C_nm'45'b_774 | C_nm'45''8853'_780 T_NoMu_764 T_NoMu_764 |
    C_nm'45''8855'_786 T_NoMu_764 T_NoMu_764
-- Once.LinCore.Core.LentFold.Layer.both
d_both_794 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () ->
  () ->
  () ->
  (AgdaAny -> AgdaAny -> AgdaAny) ->
  Maybe AgdaAny -> Maybe AgdaAny -> Maybe AgdaAny
d_both_794 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 = du_both_794 v4 v5 v6
du_both_794 ::
  (AgdaAny -> AgdaAny -> AgdaAny) ->
  Maybe AgdaAny -> Maybe AgdaAny -> Maybe AgdaAny
du_both_794 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v0 v3 v4)
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.LentFold.Layer.noMu?
d_noMu'63'_810 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Maybe T_NoMu_764
d_noMu'63'_810 ~v0 v1 = du_noMu'63'_810 v1
du_noMu'63'_810 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Maybe T_NoMu_764
du_noMu'63'_810 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_nm'45'id_766)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_nm'45'one_768)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kzero_142
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_nm'45'zero_770)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_nm'45'b_774)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kμ_146 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v1 v2
        -> coe
             du_both_794 (coe C_nm'45''8853'_780) (coe du_noMu'63'_810 (coe v1))
             (coe du_noMu'63'_810 (coe v2))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v1 v2
        -> coe
             du_both_794 (coe C_nm'45''8855'_786) (coe du_noMu'63'_810 (coe v1))
             (coe du_noMu'63'_810 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.LentFold.Layer.shapeL
d_shapeL_826 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  T_NoMu_764 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_shapeL_826 = erased
-- Once.LinCore.Core.LentFold.Layer.toFS
d_toFS_854 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  () -> T_NoMu_764 -> AgdaAny -> AgdaAny
d_toFS_854 ~v0 v1 ~v2 v3 v4 = du_toFS_854 v1 v3 v4
du_toFS_854 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  T_NoMu_764 -> AgdaAny -> AgdaAny
du_toFS_854 v0 v1 v2
  = case coe v1 of
      C_nm'45'id_766 -> coe v2
      C_nm'45'one_768 -> coe v2
      C_nm'45'b_774 -> coe v2
      C_nm'45''8853'_780 v5 v6
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v7 v8
               -> case coe v2 of
                    MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v9
                      -> coe
                           MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
                           (coe du_toFS_854 (coe v7) (coe v5) (coe v9))
                    MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v9
                      -> coe
                           MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                           (coe du_toFS_854 (coe v8) (coe v6) (coe v9))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_nm'45''8855'_786 v5 v6
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v7 v8
               -> case coe v2 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v9 v10
                      -> coe
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                           (coe du_toFS_854 (coe v7) (coe v5) (coe v9))
                           (coe du_toFS_854 (coe v8) (coe v6) (coe v10))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.LentFold.Layer.subst-⊕₁
d_subst'45''8853''8321'_898 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_subst'45''8853''8321'_898 = erased
-- Once.LinCore.Core.LentFold.Layer.subst-⊕₂
d_subst'45''8853''8322'_916 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_subst'45''8853''8322'_916 = erased
-- Once.LinCore.Core.LentFold.Layer.subst-⊗
d_subst'45''8855'_936 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  AgdaAny ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_subst'45''8855'_936 = erased
-- Once.LinCore.Core.LentFold.Layer.subst-coh
d_subst'45'coh_950 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  T_NoMu_764 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_subst'45'coh_950 = erased
