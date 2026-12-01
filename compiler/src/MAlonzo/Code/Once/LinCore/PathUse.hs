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

module MAlonzo.Code.Once.LinCore.PathUse where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Data.Fin.Base
import qualified MAlonzo.Code.Once.Spec.Context
import qualified MAlonzo.Code.Once.Spec.Grade
import qualified MAlonzo.Code.Once.Spec.Type

-- Once.LinCore.PathUse.LU
d_LU_8 a0 a1 = ()
data T_LU_8
  = C_whole_14 | C_onlyL_20 T_LU_8 | C_onlyR_26 T_LU_8 |
    C_bothLR_32 T_LU_8 T_LU_8
-- Once.LinCore.PathUse.rt
d_rt_38 ::
  Integer ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  T_LU_8 -> MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_rt_38 ~v0 v1 v2 = du_rt_38 v1 v2
du_rt_38 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  T_LU_8 -> MAlonzo.Code.Once.Spec.Type.T_Ty_8
du_rt_38 v0 v1
  = case coe v1 of
      C_whole_14 -> coe v0
      C_onlyL_20 v4
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v5 v6
               -> coe du_rt_38 (coe v5) (coe v4)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_onlyR_26 v4
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v5 v6
               -> coe du_rt_38 (coe v6) (coe v4)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_bothLR_32 v4 v5
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v6 v7
               -> coe
                    MAlonzo.Code.Once.Spec.Type.C__'42'__22
                    (coe du_rt_38 (coe v6) (coe v4)) (coe du_rt_38 (coe v7) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.PathUse._∪_
d__'8746'__54 ::
  Integer ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> T_LU_8 -> T_LU_8 -> T_LU_8
d__'8746'__54 ~v0 v1 v2 v3 = du__'8746'__54 v1 v2 v3
du__'8746'__54 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> T_LU_8 -> T_LU_8 -> T_LU_8
du__'8746'__54 v0 v1 v2
  = case coe v1 of
      C_whole_14 -> coe C_whole_14
      C_onlyL_20 v5
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v6 v7
               -> case coe v2 of
                    C_whole_14 -> coe C_whole_14
                    C_onlyL_20 v10
                      -> coe C_onlyL_20 (coe du__'8746'__54 (coe v6) (coe v5) (coe v10))
                    C_onlyR_26 v10 -> coe C_bothLR_32 v5 v10
                    C_bothLR_32 v10 v11
                      -> coe
                           C_bothLR_32 (coe du__'8746'__54 (coe v6) (coe v5) (coe v10)) v11
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_onlyR_26 v5
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v6 v7
               -> case coe v2 of
                    C_whole_14 -> coe C_whole_14
                    C_onlyL_20 v10 -> coe C_bothLR_32 v10 v5
                    C_onlyR_26 v10
                      -> coe C_onlyR_26 (coe du__'8746'__54 (coe v7) (coe v5) (coe v10))
                    C_bothLR_32 v10 v11
                      -> coe
                           C_bothLR_32 v10 (coe du__'8746'__54 (coe v7) (coe v5) (coe v11))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_bothLR_32 v5 v6
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v7 v8
               -> case coe v2 of
                    C_whole_14 -> coe C_whole_14
                    C_onlyL_20 v11
                      -> coe
                           C_bothLR_32 (coe du__'8746'__54 (coe v7) (coe v5) (coe v11)) v6
                    C_onlyR_26 v11
                      -> coe
                           C_bothLR_32 v5 (coe du__'8746'__54 (coe v8) (coe v6) (coe v11))
                    C_bothLR_32 v11 v12
                      -> coe
                           C_bothLR_32 (coe du__'8746'__54 (coe v7) (coe v5) (coe v11))
                           (coe du__'8746'__54 (coe v8) (coe v6) (coe v12))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.PathUse._⊑ₗ_
d__'8849''8343'__118 a0 a1 a2 a3 = ()
data T__'8849''8343'__118
  = C_'8849'w_126 | C_'8849'L_136 T__'8849''8343'__118 |
    C_'8849'LB_148 T__'8849''8343'__118 |
    C_'8849'R_158 T__'8849''8343'__118 |
    C_'8849'RB_170 T__'8849''8343'__118 |
    C_'8849'B_184 T__'8849''8343'__118 T__'8849''8343'__118
-- Once.LinCore.PathUse.⊑ₗ-refl
d_'8849''8343''45'refl_192 ::
  Integer ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  T_LU_8 -> T__'8849''8343'__118
d_'8849''8343''45'refl_192 ~v0 v1 v2
  = du_'8849''8343''45'refl_192 v1 v2
du_'8849''8343''45'refl_192 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  T_LU_8 -> T__'8849''8343'__118
du_'8849''8343''45'refl_192 v0 v1
  = case coe v1 of
      C_whole_14 -> coe C_'8849'w_126
      C_onlyL_20 v4
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v5 v6
               -> coe
                    C_'8849'L_136 (coe du_'8849''8343''45'refl_192 (coe v5) (coe v4))
             _ -> MAlonzo.RTE.mazUnreachableError
      C_onlyR_26 v4
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v5 v6
               -> coe
                    C_'8849'R_158 (coe du_'8849''8343''45'refl_192 (coe v6) (coe v4))
             _ -> MAlonzo.RTE.mazUnreachableError
      C_bothLR_32 v4 v5
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v6 v7
               -> coe
                    C_'8849'B_184 (coe du_'8849''8343''45'refl_192 (coe v6) (coe v4))
                    (coe du_'8849''8343''45'refl_192 (coe v7) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.PathUse.⊑ₗ-∪ˡ
d_'8849''8343''45''8746''737'_210 ::
  Integer ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  T_LU_8 -> T_LU_8 -> T__'8849''8343'__118
d_'8849''8343''45''8746''737'_210 ~v0 v1 v2 v3
  = du_'8849''8343''45''8746''737'_210 v1 v2 v3
du_'8849''8343''45''8746''737'_210 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  T_LU_8 -> T_LU_8 -> T__'8849''8343'__118
du_'8849''8343''45''8746''737'_210 v0 v1 v2
  = case coe v1 of
      C_whole_14 -> coe C_'8849'w_126
      C_onlyL_20 v5
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v6 v7
               -> case coe v2 of
                    C_whole_14 -> coe C_'8849'w_126
                    C_onlyL_20 v10
                      -> coe
                           C_'8849'L_136
                           (coe
                              du_'8849''8343''45''8746''737'_210 (coe v6) (coe v5) (coe v10))
                    C_onlyR_26 v10
                      -> coe
                           C_'8849'LB_148 (coe du_'8849''8343''45'refl_192 (coe v6) (coe v5))
                    C_bothLR_32 v10 v11
                      -> coe
                           C_'8849'LB_148
                           (coe
                              du_'8849''8343''45''8746''737'_210 (coe v6) (coe v5) (coe v10))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_onlyR_26 v5
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v6 v7
               -> case coe v2 of
                    C_whole_14 -> coe C_'8849'w_126
                    C_onlyL_20 v10
                      -> coe
                           C_'8849'RB_170 (coe du_'8849''8343''45'refl_192 (coe v7) (coe v5))
                    C_onlyR_26 v10
                      -> coe
                           C_'8849'R_158
                           (coe
                              du_'8849''8343''45''8746''737'_210 (coe v7) (coe v5) (coe v10))
                    C_bothLR_32 v10 v11
                      -> coe
                           C_'8849'RB_170
                           (coe
                              du_'8849''8343''45''8746''737'_210 (coe v7) (coe v5) (coe v11))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_bothLR_32 v5 v6
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v7 v8
               -> case coe v2 of
                    C_whole_14 -> coe C_'8849'w_126
                    C_onlyL_20 v11
                      -> coe
                           C_'8849'B_184
                           (coe
                              du_'8849''8343''45''8746''737'_210 (coe v7) (coe v5) (coe v11))
                           (coe du_'8849''8343''45'refl_192 (coe v8) (coe v6))
                    C_onlyR_26 v11
                      -> coe
                           C_'8849'B_184 (coe du_'8849''8343''45'refl_192 (coe v7) (coe v5))
                           (coe
                              du_'8849''8343''45''8746''737'_210 (coe v8) (coe v6) (coe v11))
                    C_bothLR_32 v11 v12
                      -> coe
                           C_'8849'B_184
                           (coe
                              du_'8849''8343''45''8746''737'_210 (coe v7) (coe v5) (coe v11))
                           (coe
                              du_'8849''8343''45''8746''737'_210 (coe v8) (coe v6) (coe v12))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.PathUse.⊑ₗ-∪ʳ
d_'8849''8343''45''8746''691'_220 ::
  Integer ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  T_LU_8 -> T_LU_8 -> T__'8849''8343'__118
d_'8849''8343''45''8746''691'_220 ~v0 v1 v2 v3
  = du_'8849''8343''45''8746''691'_220 v1 v2 v3
du_'8849''8343''45''8746''691'_220 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  T_LU_8 -> T_LU_8 -> T__'8849''8343'__118
du_'8849''8343''45''8746''691'_220 v0 v1 v2
  = case coe v1 of
      C_whole_14 -> coe C_'8849'w_126
      C_onlyL_20 v5
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v6 v7
               -> case coe v2 of
                    C_whole_14 -> coe C_'8849'w_126
                    C_onlyL_20 v10
                      -> coe
                           C_'8849'L_136
                           (coe
                              du_'8849''8343''45''8746''691'_220 (coe v6) (coe v5) (coe v10))
                    C_onlyR_26 v10
                      -> coe
                           C_'8849'RB_170 (coe du_'8849''8343''45'refl_192 (coe v7) (coe v10))
                    C_bothLR_32 v10 v11
                      -> coe
                           C_'8849'B_184
                           (coe
                              du_'8849''8343''45''8746''691'_220 (coe v6) (coe v5) (coe v10))
                           (coe du_'8849''8343''45'refl_192 (coe v7) (coe v11))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_onlyR_26 v5
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v6 v7
               -> case coe v2 of
                    C_whole_14 -> coe C_'8849'w_126
                    C_onlyL_20 v10
                      -> coe
                           C_'8849'LB_148 (coe du_'8849''8343''45'refl_192 (coe v6) (coe v10))
                    C_onlyR_26 v10
                      -> coe
                           C_'8849'R_158
                           (coe
                              du_'8849''8343''45''8746''691'_220 (coe v7) (coe v5) (coe v10))
                    C_bothLR_32 v10 v11
                      -> coe
                           C_'8849'B_184 (coe du_'8849''8343''45'refl_192 (coe v6) (coe v10))
                           (coe
                              du_'8849''8343''45''8746''691'_220 (coe v7) (coe v5) (coe v11))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_bothLR_32 v5 v6
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v7 v8
               -> case coe v2 of
                    C_whole_14 -> coe C_'8849'w_126
                    C_onlyL_20 v11
                      -> coe
                           C_'8849'LB_148
                           (coe
                              du_'8849''8343''45''8746''691'_220 (coe v7) (coe v5) (coe v11))
                    C_onlyR_26 v11
                      -> coe
                           C_'8849'RB_170
                           (coe
                              du_'8849''8343''45''8746''691'_220 (coe v8) (coe v6) (coe v11))
                    C_bothLR_32 v11 v12
                      -> coe
                           C_'8849'B_184
                           (coe
                              du_'8849''8343''45''8746''691'_220 (coe v7) (coe v5) (coe v11))
                           (coe
                              du_'8849''8343''45''8746''691'_220 (coe v8) (coe v6) (coe v12))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.PathUse.PUse
d_PUse_342 a0 a1 a2 = ()
data T_PUse_342
  = C_'91''93'_346 | C__'8759'__354 (Maybe T_LU_8) T_PUse_342
-- Once.LinCore.PathUse.zeroP
d_zeroP_362 ::
  Integer ->
  Integer -> MAlonzo.Code.Once.Spec.Context.T_Ctx_8 -> T_PUse_342
d_zeroP_362 ~v0 ~v1 v2 = du_zeroP_362 v2
du_zeroP_362 ::
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 -> T_PUse_342
du_zeroP_362 v0
  = case coe v0 of
      MAlonzo.Code.Once.Spec.Context.C_'8709'_12 -> coe C_'91''93'_346
      MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v2 v3
        -> coe
             C__'8759'__354 (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
             (coe du_zeroP_362 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.PathUse.singleP
d_singleP_374 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  MAlonzo.Code.Data.Fin.Base.T_Fin_10 -> T_PUse_342
d_singleP_374 ~v0 ~v1 v2 v3 = du_singleP_374 v2 v3
du_singleP_374 ::
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  MAlonzo.Code.Data.Fin.Base.T_Fin_10 -> T_PUse_342
du_singleP_374 v0 v1
  = case coe v0 of
      MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v3 v4
        -> case coe v1 of
             MAlonzo.Code.Data.Fin.Base.C_zero_12
               -> coe
                    C__'8759'__354
                    (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_whole_14))
                    (coe du_zeroP_362 (coe v3))
             MAlonzo.Code.Data.Fin.Base.C_suc_16 v6
               -> coe
                    C__'8759'__354 (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                    (coe du_singleP_374 (coe v3) (coe v6))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.PathUse.AtP
d_AtP_390 a0 a1 a2 a3 a4 = ()
data T_AtP_390 = C_here_400 | C_there_412 T_AtP_390
-- Once.LinCore.PathUse.pathP
d_pathP_424 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  MAlonzo.Code.Data.Fin.Base.T_Fin_10 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  T_AtP_390 -> T_LU_8 -> T_PUse_342
d_pathP_424 ~v0 ~v1 v2 v3 ~v4 v5 v6 = du_pathP_424 v2 v3 v5 v6
du_pathP_424 ::
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  MAlonzo.Code.Data.Fin.Base.T_Fin_10 ->
  T_AtP_390 -> T_LU_8 -> T_PUse_342
du_pathP_424 v0 v1 v2 v3
  = case coe v2 of
      C_here_400
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v8 v9
               -> coe
                    C__'8759'__354
                    (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v3))
                    (coe du_zeroP_362 (coe v8))
             _ -> MAlonzo.RTE.mazUnreachableError
      C_there_412 v9
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v11 v12
               -> case coe v1 of
                    MAlonzo.Code.Data.Fin.Base.C_suc_16 v14
                      -> coe
                           C__'8759'__354 (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                           (coe du_pathP_424 (coe v11) (coe v14) (coe v9) (coe v3))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.PathUse._∪ₘ_
d__'8746''8344'__436 ::
  Integer ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  Maybe T_LU_8 -> Maybe T_LU_8 -> Maybe T_LU_8
d__'8746''8344'__436 ~v0 v1 v2 v3 = du__'8746''8344'__436 v1 v2 v3
du__'8746''8344'__436 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  Maybe T_LU_8 -> Maybe T_LU_8 -> Maybe T_LU_8
du__'8746''8344'__436 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
               -> coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe du__'8746'__54 (coe v0) (coe v3) (coe v4))
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.PathUse._+ᵖ_
d__'43''7510'__452 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  T_PUse_342 -> T_PUse_342 -> T_PUse_342
d__'43''7510'__452 ~v0 ~v1 v2 v3 v4 = du__'43''7510'__452 v2 v3 v4
du__'43''7510'__452 ::
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  T_PUse_342 -> T_PUse_342 -> T_PUse_342
du__'43''7510'__452 v0 v1 v2
  = case coe v1 of
      C_'91''93'_346 -> coe seq (coe v2) (coe v1)
      C__'8759'__354 v6 v7
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v9 v10
               -> case coe v2 of
                    C__'8759'__354 v14 v15
                      -> coe
                           C__'8759'__354
                           (coe du__'8746''8344'__436 (coe v10) (coe v6) (coe v14))
                           (coe du__'43''7510'__452 (coe v9) (coe v7) (coe v15))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.PathUse._⊑ₘ_
d__'8849''8344'__466 a0 a1 a2 a3 = ()
data T__'8849''8344'__466
  = C_'8849'none_474 | C_'8849'just_480 T__'8849''8343'__118
-- Once.LinCore.PathUse._⊑ᵖ_
d__'8849''7510'__488 a0 a1 a2 a3 a4 = ()
data T__'8849''7510'__488
  = C_'91''93'_492 |
    C__'8759'__508 T__'8849''8344'__466 T__'8849''7510'__488
-- Once.LinCore.PathUse.⊑ₘ-refl
d_'8849''8344''45'refl_516 ::
  Integer ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  Maybe T_LU_8 -> T__'8849''8344'__466
d_'8849''8344''45'refl_516 ~v0 v1 v2
  = du_'8849''8344''45'refl_516 v1 v2
du_'8849''8344''45'refl_516 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  Maybe T_LU_8 -> T__'8849''8344'__466
du_'8849''8344''45'refl_516 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             C_'8849'just_480
             (coe du_'8849''8343''45'refl_192 (coe v0) (coe v2))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe C_'8849'none_474
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.PathUse.⊑ᵖ-refl
d_'8849''7510''45'refl_528 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  T_PUse_342 -> T__'8849''7510'__488
d_'8849''7510''45'refl_528 ~v0 ~v1 v2 v3
  = du_'8849''7510''45'refl_528 v2 v3
du_'8849''7510''45'refl_528 ::
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  T_PUse_342 -> T__'8849''7510'__488
du_'8849''7510''45'refl_528 v0 v1
  = case coe v1 of
      C_'91''93'_346 -> coe C_'91''93'_492
      C__'8759'__354 v5 v6
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v8 v9
               -> coe
                    C__'8759'__508 (coe du_'8849''8344''45'refl_516 (coe v9) (coe v5))
                    (coe du_'8849''7510''45'refl_528 (coe v8) (coe v6))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.PathUse.⊑ₘ-∪ˡ
d_'8849''8344''45''8746''737'_542 ::
  Integer ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  Maybe T_LU_8 -> Maybe T_LU_8 -> T__'8849''8344'__466
d_'8849''8344''45''8746''737'_542 ~v0 v1 v2 v3
  = du_'8849''8344''45''8746''737'_542 v1 v2 v3
du_'8849''8344''45''8746''737'_542 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  Maybe T_LU_8 -> Maybe T_LU_8 -> T__'8849''8344'__466
du_'8849''8344''45''8746''737'_542 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
               -> coe
                    C_'8849'just_480
                    (coe du_'8849''8343''45''8746''737'_210 (coe v0) (coe v3) (coe v4))
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
               -> coe
                    C_'8849'just_480
                    (coe du_'8849''8343''45'refl_192 (coe v0) (coe v3))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe C_'8849'none_474
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.PathUse.⊑ₘ-∪ʳ
d_'8849''8344''45''8746''691'_560 ::
  Integer ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  Maybe T_LU_8 -> Maybe T_LU_8 -> T__'8849''8344'__466
d_'8849''8344''45''8746''691'_560 ~v0 v1 v2 v3
  = du_'8849''8344''45''8746''691'_560 v1 v2 v3
du_'8849''8344''45''8746''691'_560 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  Maybe T_LU_8 -> Maybe T_LU_8 -> T__'8849''8344'__466
du_'8849''8344''45''8746''691'_560 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
               -> coe
                    C_'8849'just_480
                    (coe du_'8849''8343''45''8746''691'_220 (coe v0) (coe v3) (coe v4))
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
               -> coe C_'8849'none_474
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe du_'8849''8344''45'refl_516 (coe v0) (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.PathUse.⊑ᵖ-+ˡ
d_'8849''7510''45''43''737'_580 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  T_PUse_342 -> T_PUse_342 -> T__'8849''7510'__488
d_'8849''7510''45''43''737'_580 ~v0 ~v1 v2 v3 v4
  = du_'8849''7510''45''43''737'_580 v2 v3 v4
du_'8849''7510''45''43''737'_580 ::
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  T_PUse_342 -> T_PUse_342 -> T__'8849''7510'__488
du_'8849''7510''45''43''737'_580 v0 v1 v2
  = case coe v1 of
      C_'91''93'_346 -> coe seq (coe v2) (coe C_'91''93'_492)
      C__'8759'__354 v6 v7
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v9 v10
               -> case coe v2 of
                    C__'8759'__354 v14 v15
                      -> coe
                           C__'8759'__508
                           (coe
                              du_'8849''8344''45''8746''737'_542 (coe v10) (coe v6) (coe v14))
                           (coe du_'8849''7510''45''43''737'_580 (coe v9) (coe v7) (coe v15))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.PathUse.⊑ᵖ-+ʳ
d_'8849''7510''45''43''691'_600 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  T_PUse_342 -> T_PUse_342 -> T__'8849''7510'__488
d_'8849''7510''45''43''691'_600 ~v0 ~v1 v2 v3 v4
  = du_'8849''7510''45''43''691'_600 v2 v3 v4
du_'8849''7510''45''43''691'_600 ::
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  T_PUse_342 -> T_PUse_342 -> T__'8849''7510'__488
du_'8849''7510''45''43''691'_600 v0 v1 v2
  = case coe v1 of
      C_'91''93'_346 -> coe seq (coe v2) (coe C_'91''93'_492)
      C__'8759'__354 v6 v7
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v9 v10
               -> case coe v2 of
                    C__'8759'__354 v14 v15
                      -> coe
                           C__'8759'__508
                           (coe
                              du_'8849''8344''45''8746''691'_560 (coe v10) (coe v6) (coe v14))
                           (coe du_'8849''7510''45''43''691'_600 (coe v9) (coe v7) (coe v15))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.PathUse.liveP
d_liveP_616 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 -> T_PUse_342 -> Integer
d_liveP_616 ~v0 ~v1 v2 v3 = du_liveP_616 v2 v3
du_liveP_616 ::
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 -> T_PUse_342 -> Integer
du_liveP_616 v0 v1
  = case coe v1 of
      C_'91''93'_346 -> coe (0 :: Integer)
      C__'8759'__354 v5 v6
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v8 v9
               -> case coe v5 of
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v10
                      -> coe
                           addInt (coe (1 :: Integer)) (coe du_liveP_616 (coe v8) (coe v6))
                    MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                      -> coe du_liveP_616 (coe v8) (coe v6)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.PathUse._↾⁺_
d__'8638''8314'__630 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  T_PUse_342 -> MAlonzo.Code.Once.Spec.Context.T_Ctx_8
d__'8638''8314'__630 ~v0 ~v1 v2 v3 = du__'8638''8314'__630 v2 v3
du__'8638''8314'__630 ::
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  T_PUse_342 -> MAlonzo.Code.Once.Spec.Context.T_Ctx_8
du__'8638''8314'__630 v0 v1
  = case coe v0 of
      MAlonzo.Code.Once.Spec.Context.C_'8709'_12
        -> coe seq (coe v1) (coe v0)
      MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v3 v4
        -> case coe v1 of
             C__'8759'__354 v8 v9
               -> case coe v8 of
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v10
                      -> coe
                           MAlonzo.Code.Once.Spec.Context.C__'9656'__16
                           (coe du__'8638''8314'__630 (coe v3) (coe v9))
                           (coe du_rt_38 (coe v4) (coe v10))
                    MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                      -> coe du__'8638''8314'__630 (coe v3) (coe v9)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.PathUse.AgreeQ
d_AgreeQ_650 a0 a1 a2 a3 = ()
data T_AgreeQ_650
  = C_ag'45'zero_656 | C_ag'45'one_660 | C_ag'45'many_664
-- Once.LinCore.PathUse.Agree
d_Agree_672 a0 a1 a2 a3 a4 = ()
data T_Agree_672
  = C_'91''93'_676 | C__'8759'__692 T_AgreeQ_650 T_Agree_672
-- Once.LinCore.PathUse.PC
d_PC_696 a0 a1 a2 = ()
data T_PC_696
  = C_here_702 | C_inL_710 T_PC_696 | C_inR_718 T_PC_696
-- Once.LinCore.PathUse.snocL
d_snocL_728 ::
  Integer ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> T_PC_696 -> T_PC_696
d_snocL_728 ~v0 v1 ~v2 ~v3 v4 = du_snocL_728 v1 v4
du_snocL_728 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> T_PC_696 -> T_PC_696
du_snocL_728 v0 v1
  = case coe v1 of
      C_here_702 -> coe C_inL_710 (coe C_here_702)
      C_inL_710 v5
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v6 v7
               -> coe C_inL_710 (coe du_snocL_728 (coe v6) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      C_inR_718 v5
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v6 v7
               -> coe C_inR_718 (coe du_snocL_728 (coe v7) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.PathUse.snocR
d_snocR_742 ::
  Integer ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> T_PC_696 -> T_PC_696
d_snocR_742 ~v0 v1 ~v2 ~v3 v4 = du_snocR_742 v1 v4
du_snocR_742 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> T_PC_696 -> T_PC_696
du_snocR_742 v0 v1
  = case coe v1 of
      C_here_702 -> coe C_inR_718 (coe C_here_702)
      C_inL_710 v5
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v6 v7
               -> coe C_inL_710 (coe du_snocR_742 (coe v6) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      C_inR_718 v5
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v6 v7
               -> coe C_inR_718 (coe du_snocR_742 (coe v7) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.PathUse.plug
d_plug_754 ::
  Integer ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> T_PC_696 -> T_LU_8
d_plug_754 ~v0 v1 ~v2 v3 = du_plug_754 v1 v3
du_plug_754 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> T_PC_696 -> T_LU_8
du_plug_754 v0 v1
  = case coe v1 of
      C_here_702 -> coe C_whole_14
      C_inL_710 v5
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v6 v7
               -> coe C_onlyL_20 (coe du_plug_754 (coe v6) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      C_inR_718 v5
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v6 v7
               -> coe C_onlyR_26 (coe du_plug_754 (coe v7) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.PathUse.rt-plug
d_rt'45'plug_768 ::
  Integer ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  T_PC_696 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_rt'45'plug_768 = erased
-- Once.LinCore.PathUse.pathAt
d_pathAt_782 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  MAlonzo.Code.Data.Fin.Base.T_Fin_10 -> T_LU_8 -> T_PUse_342
d_pathAt_782 ~v0 ~v1 v2 v3 v4 = du_pathAt_782 v2 v3 v4
du_pathAt_782 ::
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  MAlonzo.Code.Data.Fin.Base.T_Fin_10 -> T_LU_8 -> T_PUse_342
du_pathAt_782 v0 v1 v2
  = case coe v0 of
      MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v4 v5
        -> case coe v1 of
             MAlonzo.Code.Data.Fin.Base.C_zero_12
               -> coe
                    C__'8759'__354
                    (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2))
                    (coe du_zeroP_362 (coe v4))
             MAlonzo.Code.Data.Fin.Base.C_suc_16 v7
               -> coe
                    C__'8759'__354 (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                    (coe du_pathAt_782 (coe v4) (coe v7) (coe v2))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.PathUse.⊑ₗ-trans
d_'8849''8343''45'trans_808 ::
  Integer ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  T_LU_8 ->
  T_LU_8 ->
  T_LU_8 ->
  T__'8849''8343'__118 ->
  T__'8849''8343'__118 -> T__'8849''8343'__118
d_'8849''8343''45'trans_808 ~v0 v1 v2 v3 v4 v5 v6
  = du_'8849''8343''45'trans_808 v1 v2 v3 v4 v5 v6
du_'8849''8343''45'trans_808 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  T_LU_8 ->
  T_LU_8 ->
  T_LU_8 ->
  T__'8849''8343'__118 ->
  T__'8849''8343'__118 -> T__'8849''8343'__118
du_'8849''8343''45'trans_808 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      C_'8849'w_126 -> coe C_'8849'w_126
      C_'8849'L_136 v10
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v11 v12
               -> case coe v2 of
                    C_onlyL_20 v15
                      -> case coe v3 of
                           C_onlyL_20 v18
                             -> case coe v4 of
                                  C_'8849'L_136 v23
                                    -> case coe v1 of
                                         C_onlyL_20 v26
                                           -> coe
                                                C_'8849'L_136
                                                (coe
                                                   du_'8849''8343''45'trans_808 (coe v11) (coe v26)
                                                   (coe v15) (coe v18) (coe v23) (coe v10))
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_'8849'LB_148 v11
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v12 v13
               -> case coe v2 of
                    C_onlyL_20 v16
                      -> case coe v3 of
                           C_bothLR_32 v19 v20
                             -> case coe v4 of
                                  C_'8849'L_136 v25
                                    -> case coe v1 of
                                         C_onlyL_20 v28
                                           -> coe
                                                C_'8849'LB_148
                                                (coe
                                                   du_'8849''8343''45'trans_808 (coe v12) (coe v28)
                                                   (coe v16) (coe v19) (coe v25) (coe v11))
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_'8849'R_158 v10
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v11 v12
               -> case coe v2 of
                    C_onlyR_26 v15
                      -> case coe v3 of
                           C_onlyR_26 v18
                             -> case coe v4 of
                                  C_'8849'R_158 v23
                                    -> case coe v1 of
                                         C_onlyR_26 v26
                                           -> coe
                                                C_'8849'R_158
                                                (coe
                                                   du_'8849''8343''45'trans_808 (coe v12) (coe v26)
                                                   (coe v15) (coe v18) (coe v23) (coe v10))
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_'8849'RB_170 v11
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v12 v13
               -> case coe v2 of
                    C_onlyR_26 v16
                      -> case coe v3 of
                           C_bothLR_32 v19 v20
                             -> case coe v4 of
                                  C_'8849'R_158 v25
                                    -> case coe v1 of
                                         C_onlyR_26 v28
                                           -> coe
                                                C_'8849'RB_170
                                                (coe
                                                   du_'8849''8343''45'trans_808 (coe v13) (coe v28)
                                                   (coe v16) (coe v20) (coe v25) (coe v11))
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_'8849'B_184 v12 v13
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v14 v15
               -> case coe v2 of
                    C_bothLR_32 v18 v19
                      -> case coe v3 of
                           C_bothLR_32 v22 v23
                             -> case coe v4 of
                                  C_'8849'LB_148 v29
                                    -> case coe v1 of
                                         C_onlyL_20 v32
                                           -> coe
                                                C_'8849'LB_148
                                                (coe
                                                   du_'8849''8343''45'trans_808 (coe v14) (coe v32)
                                                   (coe v18) (coe v22) (coe v29) (coe v12))
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  C_'8849'RB_170 v29
                                    -> case coe v1 of
                                         C_onlyR_26 v32
                                           -> coe
                                                C_'8849'RB_170
                                                (coe
                                                   du_'8849''8343''45'trans_808 (coe v15) (coe v32)
                                                   (coe v19) (coe v23) (coe v29) (coe v13))
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  C_'8849'B_184 v30 v31
                                    -> case coe v1 of
                                         C_bothLR_32 v34 v35
                                           -> coe
                                                C_'8849'B_184
                                                (coe
                                                   du_'8849''8343''45'trans_808 (coe v14) (coe v34)
                                                   (coe v18) (coe v22) (coe v30) (coe v12))
                                                (coe
                                                   du_'8849''8343''45'trans_808 (coe v15) (coe v35)
                                                   (coe v19) (coe v23) (coe v31) (coe v13))
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.PathUse.⊑ₘ-trans
d_'8849''8344''45'trans_854 ::
  Integer ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  Maybe T_LU_8 ->
  Maybe T_LU_8 ->
  Maybe T_LU_8 ->
  T__'8849''8344'__466 ->
  T__'8849''8344'__466 -> T__'8849''8344'__466
d_'8849''8344''45'trans_854 ~v0 v1 v2 v3 v4 v5 v6
  = du_'8849''8344''45'trans_854 v1 v2 v3 v4 v5 v6
du_'8849''8344''45'trans_854 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  Maybe T_LU_8 ->
  Maybe T_LU_8 ->
  Maybe T_LU_8 ->
  T__'8849''8344'__466 ->
  T__'8849''8344'__466 -> T__'8849''8344'__466
du_'8849''8344''45'trans_854 v0 v1 v2 v3 v4 v5
  = case coe v4 of
      C_'8849'none_474 -> coe C_'8849'none_474
      C_'8849'just_480 v8
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v9
               -> case coe v2 of
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v10
                      -> case coe v5 of
                           C_'8849'just_480 v13
                             -> case coe v3 of
                                  MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v14
                                    -> coe
                                         C_'8849'just_480
                                         (coe
                                            du_'8849''8343''45'trans_808 (coe v0) (coe v9) (coe v10)
                                            (coe v14) (coe v8) (coe v13))
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.PathUse.⊑ᵖ-trans
d_'8849''7510''45'trans_874 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  T_PUse_342 ->
  T_PUse_342 ->
  T_PUse_342 ->
  T__'8849''7510'__488 ->
  T__'8849''7510'__488 -> T__'8849''7510'__488
d_'8849''7510''45'trans_874 ~v0 ~v1 v2 v3 v4 v5 v6 v7
  = du_'8849''7510''45'trans_874 v2 v3 v4 v5 v6 v7
du_'8849''7510''45'trans_874 ::
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  T_PUse_342 ->
  T_PUse_342 ->
  T_PUse_342 ->
  T__'8849''7510'__488 ->
  T__'8849''7510'__488 -> T__'8849''7510'__488
du_'8849''7510''45'trans_874 v0 v1 v2 v3 v4 v5
  = case coe v4 of
      C_'91''93'_492 -> coe seq (coe v5) (coe v4)
      C__'8759'__508 v13 v14
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v16 v17
               -> case coe v1 of
                    C__'8759'__354 v21 v22
                      -> case coe v2 of
                           C__'8759'__354 v26 v27
                             -> case coe v5 of
                                  C__'8759'__508 v35 v36
                                    -> case coe v3 of
                                         C__'8759'__354 v40 v41
                                           -> coe
                                                C__'8759'__508
                                                (coe
                                                   du_'8849''8344''45'trans_854 (coe v17) (coe v21)
                                                   (coe v26) (coe v40) (coe v13) (coe v35))
                                                (coe
                                                   du_'8849''7510''45'trans_874 (coe v16) (coe v22)
                                                   (coe v27) (coe v41) (coe v14) (coe v36))
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.PathUse.hdP
d_hdP_892 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> T_PUse_342 -> Maybe T_LU_8
d_hdP_892 ~v0 ~v1 ~v2 ~v3 v4 = du_hdP_892 v4
du_hdP_892 :: T_PUse_342 -> Maybe T_LU_8
du_hdP_892 v0
  = case coe v0 of
      C__'8759'__354 v4 v5 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.PathUse.tlP
d_tlP_906 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> T_PUse_342 -> T_PUse_342
d_tlP_906 ~v0 ~v1 ~v2 ~v3 v4 = du_tlP_906 v4
du_tlP_906 :: T_PUse_342 -> T_PUse_342
du_tlP_906 v0
  = case coe v0 of
      C__'8759'__354 v4 v5 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.PathUse.⊑ᵖ-hdw
d_'8849''7510''45'hdw_922 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  T_PUse_342 -> T__'8849''7510'__488
d_'8849''7510''45'hdw_922 ~v0 ~v1 v2 ~v3 v4
  = du_'8849''7510''45'hdw_922 v2 v4
du_'8849''7510''45'hdw_922 ::
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  T_PUse_342 -> T__'8849''7510'__488
du_'8849''7510''45'hdw_922 v0 v1
  = case coe v1 of
      C__'8759'__354 v5 v6
        -> case coe v5 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
               -> coe
                    C__'8759'__508 (coe C_'8849'just_480 (coe C_'8849'w_126))
                    (coe du_'8849''7510''45'refl_528 (coe v0) (coe v6))
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
               -> coe
                    C__'8759'__508 (coe C_'8849'none_474)
                    (coe du_'8849''7510''45'refl_528 (coe v0) (coe v6))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.PathUse.⊑ᵖ-zero
d_'8849''7510''45'zero_938 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  T_PUse_342 -> T__'8849''7510'__488
d_'8849''7510''45'zero_938 ~v0 ~v1 v2 v3
  = du_'8849''7510''45'zero_938 v2 v3
du_'8849''7510''45'zero_938 ::
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  T_PUse_342 -> T__'8849''7510'__488
du_'8849''7510''45'zero_938 v0 v1
  = case coe v1 of
      C_'91''93'_346 -> coe C_'91''93'_492
      C__'8759'__354 v5 v6
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v8 v9
               -> coe
                    C__'8759'__508 (coe C_'8849'none_474)
                    (coe du_'8849''7510''45'zero_938 (coe v8) (coe v6))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.PathUse.agree-zero
d_agree'45'zero_950 ::
  Integer ->
  Integer -> MAlonzo.Code.Once.Spec.Context.T_Ctx_8 -> T_Agree_672
d_agree'45'zero_950 ~v0 ~v1 v2 = du_agree'45'zero_950 v2
du_agree'45'zero_950 ::
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 -> T_Agree_672
du_agree'45'zero_950 v0
  = case coe v0 of
      MAlonzo.Code.Once.Spec.Context.C_'8709'_12 -> coe C_'91''93'_676
      MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v2 v3
        -> coe
             C__'8759'__692 (coe C_ag'45'zero_656)
             (coe du_agree'45'zero_950 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.PathUse.agree-pathAt
d_agree'45'pathAt_966 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  MAlonzo.Code.Data.Fin.Base.T_Fin_10 -> T_LU_8 -> T_Agree_672
d_agree'45'pathAt_966 ~v0 ~v1 v2 v3 ~v4
  = du_agree'45'pathAt_966 v2 v3
du_agree'45'pathAt_966 ::
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  MAlonzo.Code.Data.Fin.Base.T_Fin_10 -> T_Agree_672
du_agree'45'pathAt_966 v0 v1
  = case coe v0 of
      MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v3 v4
        -> case coe v1 of
             MAlonzo.Code.Data.Fin.Base.C_zero_12
               -> coe
                    C__'8759'__692 (coe C_ag'45'one_660)
                    (coe du_agree'45'zero_950 (coe v3))
             MAlonzo.Code.Data.Fin.Base.C_suc_16 v6
               -> coe
                    C__'8759'__692 (coe C_ag'45'zero_656)
                    (coe du_agree'45'pathAt_966 (coe v3) (coe v6))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.PathUse.agree-pathAt′
d_agree'45'pathAt'8242'_996 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  MAlonzo.Code.Data.Fin.Base.T_Fin_10 ->
  T_LU_8 ->
  T_LU_8 ->
  MAlonzo.Code.Once.Spec.Context.T_Usage_34 ->
  T_Agree_672 -> T_Agree_672
d_agree'45'pathAt'8242'_996 ~v0 ~v1 v2 v3 ~v4 ~v5 v6 v7
  = du_agree'45'pathAt'8242'_996 v2 v3 v6 v7
du_agree'45'pathAt'8242'_996 ::
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  MAlonzo.Code.Data.Fin.Base.T_Fin_10 ->
  MAlonzo.Code.Once.Spec.Context.T_Usage_34 ->
  T_Agree_672 -> T_Agree_672
du_agree'45'pathAt'8242'_996 v0 v1 v2 v3
  = case coe v0 of
      MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v5 v6
        -> case coe v1 of
             MAlonzo.Code.Data.Fin.Base.C_zero_12
               -> case coe v3 of
                    C__'8759'__692 v15 v16
                      -> case coe v15 of
                           C_ag'45'one_660 -> coe C__'8759'__692 (coe C_ag'45'one_660) v16
                           C_ag'45'many_664 -> coe C__'8759'__692 (coe C_ag'45'many_664) v16
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             MAlonzo.Code.Data.Fin.Base.C_suc_16 v8
               -> case coe v3 of
                    C__'8759'__692 v16 v17
                      -> case coe v2 of
                           MAlonzo.Code.Once.Spec.Context.C__'8759'__40 v19 v20
                             -> coe
                                  seq (coe v16)
                                  (coe
                                     C__'8759'__692 (coe C_ag'45'zero_656)
                                     (coe
                                        du_agree'45'pathAt'8242'_996 (coe v5) (coe v8) (coe v20)
                                        (coe v17)))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.PathUse.agreeQ-+
d_agreeQ'45''43'_1042 ::
  Integer ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  Maybe T_LU_8 ->
  Maybe T_LU_8 ->
  MAlonzo.Code.Once.Spec.Grade.T_Quantity_6 ->
  MAlonzo.Code.Once.Spec.Grade.T_Quantity_6 ->
  T_AgreeQ_650 -> T_AgreeQ_650 -> T_AgreeQ_650
d_agreeQ'45''43'_1042 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7
  = du_agreeQ'45''43'_1042 v6 v7
du_agreeQ'45''43'_1042 ::
  T_AgreeQ_650 -> T_AgreeQ_650 -> T_AgreeQ_650
du_agreeQ'45''43'_1042 v0 v1
  = case coe v0 of
      C_ag'45'zero_656
        -> case coe v1 of
             C_ag'45'zero_656 -> coe v1
             C_ag'45'one_660 -> coe C_ag'45'one_660
             C_ag'45'many_664 -> coe C_ag'45'many_664
             _ -> MAlonzo.RTE.mazUnreachableError
      C_ag'45'one_660
        -> case coe v1 of
             C_ag'45'zero_656 -> coe C_ag'45'one_660
             C_ag'45'one_660 -> coe C_ag'45'many_664
             C_ag'45'many_664 -> coe C_ag'45'many_664
             _ -> MAlonzo.RTE.mazUnreachableError
      C_ag'45'many_664 -> coe seq (coe v1) (coe C_ag'45'many_664)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.PathUse.agree-+
d_agree'45''43'_1058 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  T_PUse_342 ->
  T_PUse_342 ->
  MAlonzo.Code.Once.Spec.Context.T_Usage_34 ->
  MAlonzo.Code.Once.Spec.Context.T_Usage_34 ->
  T_Agree_672 -> T_Agree_672 -> T_Agree_672
d_agree'45''43'_1058 ~v0 ~v1 v2 v3 v4 v5 v6 v7 v8
  = du_agree'45''43'_1058 v2 v3 v4 v5 v6 v7 v8
du_agree'45''43'_1058 ::
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  T_PUse_342 ->
  T_PUse_342 ->
  MAlonzo.Code.Once.Spec.Context.T_Usage_34 ->
  MAlonzo.Code.Once.Spec.Context.T_Usage_34 ->
  T_Agree_672 -> T_Agree_672 -> T_Agree_672
du_agree'45''43'_1058 v0 v1 v2 v3 v4 v5 v6
  = case coe v5 of
      C_'91''93'_676 -> coe seq (coe v6) (coe v5)
      C__'8759'__692 v14 v15
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v17 v18
               -> case coe v1 of
                    C__'8759'__354 v22 v23
                      -> case coe v3 of
                           MAlonzo.Code.Once.Spec.Context.C__'8759'__40 v25 v26
                             -> case coe v6 of
                                  C__'8759'__692 v34 v35
                                    -> case coe v2 of
                                         C__'8759'__354 v39 v40
                                           -> case coe v4 of
                                                MAlonzo.Code.Once.Spec.Context.C__'8759'__40 v42 v43
                                                  -> coe
                                                       C__'8759'__692
                                                       (coe
                                                          du_agreeQ'45''43'_1042 (coe v14)
                                                          (coe v34))
                                                       (coe
                                                          du_agree'45''43'_1058 (coe v17) (coe v23)
                                                          (coe v40) (coe v26) (coe v43) (coe v15)
                                                          (coe v35))
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.PathUse.agreeQ-⊔
d_agreeQ'45''8852'_1080 ::
  Integer ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  Maybe T_LU_8 ->
  Maybe T_LU_8 ->
  MAlonzo.Code.Once.Spec.Grade.T_Quantity_6 ->
  MAlonzo.Code.Once.Spec.Grade.T_Quantity_6 ->
  T_AgreeQ_650 -> T_AgreeQ_650 -> T_AgreeQ_650
d_agreeQ'45''8852'_1080 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7
  = du_agreeQ'45''8852'_1080 v6 v7
du_agreeQ'45''8852'_1080 ::
  T_AgreeQ_650 -> T_AgreeQ_650 -> T_AgreeQ_650
du_agreeQ'45''8852'_1080 v0 v1
  = case coe v0 of
      C_ag'45'zero_656
        -> case coe v1 of
             C_ag'45'zero_656 -> coe v1
             C_ag'45'one_660 -> coe C_ag'45'one_660
             C_ag'45'many_664 -> coe C_ag'45'many_664
             _ -> MAlonzo.RTE.mazUnreachableError
      C_ag'45'one_660
        -> case coe v1 of
             C_ag'45'zero_656 -> coe C_ag'45'one_660
             C_ag'45'one_660 -> coe C_ag'45'one_660
             C_ag'45'many_664 -> coe C_ag'45'many_664
             _ -> MAlonzo.RTE.mazUnreachableError
      C_ag'45'many_664 -> coe seq (coe v1) (coe C_ag'45'many_664)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.PathUse.agree-⊔
d_agree'45''8852'_1096 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  T_PUse_342 ->
  T_PUse_342 ->
  MAlonzo.Code.Once.Spec.Context.T_Usage_34 ->
  MAlonzo.Code.Once.Spec.Context.T_Usage_34 ->
  T_Agree_672 -> T_Agree_672 -> T_Agree_672
d_agree'45''8852'_1096 ~v0 ~v1 v2 v3 v4 v5 v6 v7 v8
  = du_agree'45''8852'_1096 v2 v3 v4 v5 v6 v7 v8
du_agree'45''8852'_1096 ::
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  T_PUse_342 ->
  T_PUse_342 ->
  MAlonzo.Code.Once.Spec.Context.T_Usage_34 ->
  MAlonzo.Code.Once.Spec.Context.T_Usage_34 ->
  T_Agree_672 -> T_Agree_672 -> T_Agree_672
du_agree'45''8852'_1096 v0 v1 v2 v3 v4 v5 v6
  = case coe v5 of
      C_'91''93'_676 -> coe seq (coe v6) (coe v5)
      C__'8759'__692 v14 v15
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v17 v18
               -> case coe v1 of
                    C__'8759'__354 v22 v23
                      -> case coe v3 of
                           MAlonzo.Code.Once.Spec.Context.C__'8759'__40 v25 v26
                             -> case coe v6 of
                                  C__'8759'__692 v34 v35
                                    -> case coe v2 of
                                         C__'8759'__354 v39 v40
                                           -> case coe v4 of
                                                MAlonzo.Code.Once.Spec.Context.C__'8759'__40 v42 v43
                                                  -> coe
                                                       C__'8759'__692
                                                       (coe
                                                          du_agreeQ'45''8852'_1080 (coe v14)
                                                          (coe v34))
                                                       (coe
                                                          du_agree'45''8852'_1096 (coe v17)
                                                          (coe v23) (coe v40) (coe v26) (coe v43)
                                                          (coe v15) (coe v35))
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.PathUse.agree-*One
d_agree'45''42'One_1116 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  T_PUse_342 ->
  MAlonzo.Code.Once.Spec.Context.T_Usage_34 ->
  T_Agree_672 -> T_Agree_672
d_agree'45''42'One_1116 ~v0 ~v1 v2 v3 v4 v5
  = du_agree'45''42'One_1116 v2 v3 v4 v5
du_agree'45''42'One_1116 ::
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  T_PUse_342 ->
  MAlonzo.Code.Once.Spec.Context.T_Usage_34 ->
  T_Agree_672 -> T_Agree_672
du_agree'45''42'One_1116 v0 v1 v2 v3
  = case coe v3 of
      C_'91''93'_676 -> coe v3
      C__'8759'__692 v11 v12
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v14 v15
               -> case coe v1 of
                    C__'8759'__354 v19 v20
                      -> case coe v2 of
                           MAlonzo.Code.Once.Spec.Context.C__'8759'__40 v22 v23
                             -> case coe v11 of
                                  C_ag'45'zero_656
                                    -> coe
                                         C__'8759'__692 v11
                                         (coe
                                            du_agree'45''42'One_1116 (coe v14) (coe v20) (coe v23)
                                            (coe v12))
                                  C_ag'45'one_660
                                    -> coe
                                         C__'8759'__692 (coe C_ag'45'one_660)
                                         (coe
                                            du_agree'45''42'One_1116 (coe v14) (coe v20) (coe v23)
                                            (coe v12))
                                  C_ag'45'many_664
                                    -> coe
                                         C__'8759'__692 (coe C_ag'45'many_664)
                                         (coe
                                            du_agree'45''42'One_1116 (coe v14) (coe v20) (coe v23)
                                            (coe v12))
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.PathUse.agree-*Many
d_agree'45''42'Many_1134 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  T_PUse_342 ->
  MAlonzo.Code.Once.Spec.Context.T_Usage_34 ->
  T_Agree_672 -> T_Agree_672
d_agree'45''42'Many_1134 ~v0 ~v1 v2 v3 v4 v5
  = du_agree'45''42'Many_1134 v2 v3 v4 v5
du_agree'45''42'Many_1134 ::
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  T_PUse_342 ->
  MAlonzo.Code.Once.Spec.Context.T_Usage_34 ->
  T_Agree_672 -> T_Agree_672
du_agree'45''42'Many_1134 v0 v1 v2 v3
  = case coe v3 of
      C_'91''93'_676 -> coe v3
      C__'8759'__692 v11 v12
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v14 v15
               -> case coe v1 of
                    C__'8759'__354 v19 v20
                      -> case coe v2 of
                           MAlonzo.Code.Once.Spec.Context.C__'8759'__40 v22 v23
                             -> case coe v11 of
                                  C_ag'45'zero_656
                                    -> coe
                                         C__'8759'__692 v11
                                         (coe
                                            du_agree'45''42'Many_1134 (coe v14) (coe v20) (coe v23)
                                            (coe v12))
                                  C_ag'45'one_660
                                    -> coe
                                         C__'8759'__692 (coe C_ag'45'many_664)
                                         (coe
                                            du_agree'45''42'Many_1134 (coe v14) (coe v20) (coe v23)
                                            (coe v12))
                                  C_ag'45'many_664
                                    -> coe
                                         C__'8759'__692 (coe C_ag'45'many_664)
                                         (coe
                                            du_agree'45''42'Many_1134 (coe v14) (coe v20) (coe v23)
                                            (coe v12))
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.PathUse.agree-tl
d_agree'45'tl_1156 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  T_PUse_342 ->
  MAlonzo.Code.Once.Spec.Grade.T_Quantity_6 ->
  MAlonzo.Code.Once.Spec.Context.T_Usage_34 ->
  T_Agree_672 -> T_Agree_672
d_agree'45'tl_1156 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7
  = du_agree'45'tl_1156 v7
du_agree'45'tl_1156 :: T_Agree_672 -> T_Agree_672
du_agree'45'tl_1156 v0
  = case coe v0 of
      C__'8759'__692 v8 v9 -> coe v9
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.PathUse.agree-hd0
d_agree'45'hd0_1174 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  T_PUse_342 ->
  MAlonzo.Code.Once.Spec.Context.T_Usage_34 ->
  T_Agree_672 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_agree'45'hd0_1174 = erased
-- Once.LinCore.PathUse.zero-+ᵖ
d_zero'45''43''7510'_1186 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  T_PUse_342 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_zero'45''43''7510'_1186 = erased
