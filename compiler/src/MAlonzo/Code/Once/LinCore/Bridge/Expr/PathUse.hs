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

module MAlonzo.Code.Once.LinCore.Bridge.Expr.PathUse where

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

-- Once.LinCore.Bridge.Expr.PathUse.LU
d_LU_12 a0 a1 = ()
data T_LU_12
  = C_whole_18 | C_onlyL_24 T_LU_12 | C_onlyR_30 T_LU_12 |
    C_bothLR_36 T_LU_12 T_LU_12
-- Once.LinCore.Bridge.Expr.PathUse.rt
d_rt_42 ::
  Integer ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  T_LU_12 -> MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_rt_42 ~v0 v1 v2 = du_rt_42 v1 v2
du_rt_42 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  T_LU_12 -> MAlonzo.Code.Once.Spec.Type.T_Ty_8
du_rt_42 v0 v1
  = case coe v1 of
      C_whole_18 -> coe v0
      C_onlyL_24 v4
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v5 v6
               -> coe du_rt_42 (coe v5) (coe v4)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_onlyR_30 v4
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v5 v6
               -> coe du_rt_42 (coe v6) (coe v4)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_bothLR_36 v4 v5
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v6 v7
               -> coe
                    MAlonzo.Code.Once.Spec.Type.C__'42'__22
                    (coe du_rt_42 (coe v6) (coe v4)) (coe du_rt_42 (coe v7) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Expr.PathUse._∪_
d__'8746'__58 ::
  Integer ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> T_LU_12 -> T_LU_12 -> T_LU_12
d__'8746'__58 ~v0 v1 v2 v3 = du__'8746'__58 v1 v2 v3
du__'8746'__58 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> T_LU_12 -> T_LU_12 -> T_LU_12
du__'8746'__58 v0 v1 v2
  = case coe v1 of
      C_whole_18 -> coe C_whole_18
      C_onlyL_24 v5
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v6 v7
               -> case coe v2 of
                    C_whole_18 -> coe C_whole_18
                    C_onlyL_24 v10
                      -> coe C_onlyL_24 (coe du__'8746'__58 (coe v6) (coe v5) (coe v10))
                    C_onlyR_30 v10 -> coe C_bothLR_36 v5 v10
                    C_bothLR_36 v10 v11
                      -> coe
                           C_bothLR_36 (coe du__'8746'__58 (coe v6) (coe v5) (coe v10)) v11
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_onlyR_30 v5
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v6 v7
               -> case coe v2 of
                    C_whole_18 -> coe C_whole_18
                    C_onlyL_24 v10 -> coe C_bothLR_36 v10 v5
                    C_onlyR_30 v10
                      -> coe C_onlyR_30 (coe du__'8746'__58 (coe v7) (coe v5) (coe v10))
                    C_bothLR_36 v10 v11
                      -> coe
                           C_bothLR_36 v10 (coe du__'8746'__58 (coe v7) (coe v5) (coe v11))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_bothLR_36 v5 v6
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v7 v8
               -> case coe v2 of
                    C_whole_18 -> coe C_whole_18
                    C_onlyL_24 v11
                      -> coe
                           C_bothLR_36 (coe du__'8746'__58 (coe v7) (coe v5) (coe v11)) v6
                    C_onlyR_30 v11
                      -> coe
                           C_bothLR_36 v5 (coe du__'8746'__58 (coe v8) (coe v6) (coe v11))
                    C_bothLR_36 v11 v12
                      -> coe
                           C_bothLR_36 (coe du__'8746'__58 (coe v7) (coe v5) (coe v11))
                           (coe du__'8746'__58 (coe v8) (coe v6) (coe v12))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Expr.PathUse._⊑ₗ_
d__'8849''8343'__122 a0 a1 a2 a3 = ()
data T__'8849''8343'__122
  = C_'8849'w_130 | C_'8849'L_140 T__'8849''8343'__122 |
    C_'8849'LB_152 T__'8849''8343'__122 |
    C_'8849'R_162 T__'8849''8343'__122 |
    C_'8849'RB_174 T__'8849''8343'__122 |
    C_'8849'B_188 T__'8849''8343'__122 T__'8849''8343'__122
-- Once.LinCore.Bridge.Expr.PathUse.⊑ₗ-refl
d_'8849''8343''45'refl_196 ::
  Integer ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  T_LU_12 -> T__'8849''8343'__122
d_'8849''8343''45'refl_196 ~v0 v1 v2
  = du_'8849''8343''45'refl_196 v1 v2
du_'8849''8343''45'refl_196 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  T_LU_12 -> T__'8849''8343'__122
du_'8849''8343''45'refl_196 v0 v1
  = case coe v1 of
      C_whole_18 -> coe C_'8849'w_130
      C_onlyL_24 v4
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v5 v6
               -> coe
                    C_'8849'L_140 (coe du_'8849''8343''45'refl_196 (coe v5) (coe v4))
             _ -> MAlonzo.RTE.mazUnreachableError
      C_onlyR_30 v4
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v5 v6
               -> coe
                    C_'8849'R_162 (coe du_'8849''8343''45'refl_196 (coe v6) (coe v4))
             _ -> MAlonzo.RTE.mazUnreachableError
      C_bothLR_36 v4 v5
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v6 v7
               -> coe
                    C_'8849'B_188 (coe du_'8849''8343''45'refl_196 (coe v6) (coe v4))
                    (coe du_'8849''8343''45'refl_196 (coe v7) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Expr.PathUse.⊑ₗ-∪ˡ
d_'8849''8343''45''8746''737'_214 ::
  Integer ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  T_LU_12 -> T_LU_12 -> T__'8849''8343'__122
d_'8849''8343''45''8746''737'_214 ~v0 v1 v2 v3
  = du_'8849''8343''45''8746''737'_214 v1 v2 v3
du_'8849''8343''45''8746''737'_214 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  T_LU_12 -> T_LU_12 -> T__'8849''8343'__122
du_'8849''8343''45''8746''737'_214 v0 v1 v2
  = case coe v1 of
      C_whole_18 -> coe C_'8849'w_130
      C_onlyL_24 v5
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v6 v7
               -> case coe v2 of
                    C_whole_18 -> coe C_'8849'w_130
                    C_onlyL_24 v10
                      -> coe
                           C_'8849'L_140
                           (coe
                              du_'8849''8343''45''8746''737'_214 (coe v6) (coe v5) (coe v10))
                    C_onlyR_30 v10
                      -> coe
                           C_'8849'LB_152 (coe du_'8849''8343''45'refl_196 (coe v6) (coe v5))
                    C_bothLR_36 v10 v11
                      -> coe
                           C_'8849'LB_152
                           (coe
                              du_'8849''8343''45''8746''737'_214 (coe v6) (coe v5) (coe v10))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_onlyR_30 v5
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v6 v7
               -> case coe v2 of
                    C_whole_18 -> coe C_'8849'w_130
                    C_onlyL_24 v10
                      -> coe
                           C_'8849'RB_174 (coe du_'8849''8343''45'refl_196 (coe v7) (coe v5))
                    C_onlyR_30 v10
                      -> coe
                           C_'8849'R_162
                           (coe
                              du_'8849''8343''45''8746''737'_214 (coe v7) (coe v5) (coe v10))
                    C_bothLR_36 v10 v11
                      -> coe
                           C_'8849'RB_174
                           (coe
                              du_'8849''8343''45''8746''737'_214 (coe v7) (coe v5) (coe v11))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_bothLR_36 v5 v6
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v7 v8
               -> case coe v2 of
                    C_whole_18 -> coe C_'8849'w_130
                    C_onlyL_24 v11
                      -> coe
                           C_'8849'B_188
                           (coe
                              du_'8849''8343''45''8746''737'_214 (coe v7) (coe v5) (coe v11))
                           (coe du_'8849''8343''45'refl_196 (coe v8) (coe v6))
                    C_onlyR_30 v11
                      -> coe
                           C_'8849'B_188 (coe du_'8849''8343''45'refl_196 (coe v7) (coe v5))
                           (coe
                              du_'8849''8343''45''8746''737'_214 (coe v8) (coe v6) (coe v11))
                    C_bothLR_36 v11 v12
                      -> coe
                           C_'8849'B_188
                           (coe
                              du_'8849''8343''45''8746''737'_214 (coe v7) (coe v5) (coe v11))
                           (coe
                              du_'8849''8343''45''8746''737'_214 (coe v8) (coe v6) (coe v12))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Expr.PathUse.⊑ₗ-∪ʳ
d_'8849''8343''45''8746''691'_224 ::
  Integer ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  T_LU_12 -> T_LU_12 -> T__'8849''8343'__122
d_'8849''8343''45''8746''691'_224 ~v0 v1 v2 v3
  = du_'8849''8343''45''8746''691'_224 v1 v2 v3
du_'8849''8343''45''8746''691'_224 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  T_LU_12 -> T_LU_12 -> T__'8849''8343'__122
du_'8849''8343''45''8746''691'_224 v0 v1 v2
  = case coe v1 of
      C_whole_18 -> coe C_'8849'w_130
      C_onlyL_24 v5
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v6 v7
               -> case coe v2 of
                    C_whole_18 -> coe C_'8849'w_130
                    C_onlyL_24 v10
                      -> coe
                           C_'8849'L_140
                           (coe
                              du_'8849''8343''45''8746''691'_224 (coe v6) (coe v5) (coe v10))
                    C_onlyR_30 v10
                      -> coe
                           C_'8849'RB_174 (coe du_'8849''8343''45'refl_196 (coe v7) (coe v10))
                    C_bothLR_36 v10 v11
                      -> coe
                           C_'8849'B_188
                           (coe
                              du_'8849''8343''45''8746''691'_224 (coe v6) (coe v5) (coe v10))
                           (coe du_'8849''8343''45'refl_196 (coe v7) (coe v11))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_onlyR_30 v5
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v6 v7
               -> case coe v2 of
                    C_whole_18 -> coe C_'8849'w_130
                    C_onlyL_24 v10
                      -> coe
                           C_'8849'LB_152 (coe du_'8849''8343''45'refl_196 (coe v6) (coe v10))
                    C_onlyR_30 v10
                      -> coe
                           C_'8849'R_162
                           (coe
                              du_'8849''8343''45''8746''691'_224 (coe v7) (coe v5) (coe v10))
                    C_bothLR_36 v10 v11
                      -> coe
                           C_'8849'B_188 (coe du_'8849''8343''45'refl_196 (coe v6) (coe v10))
                           (coe
                              du_'8849''8343''45''8746''691'_224 (coe v7) (coe v5) (coe v11))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_bothLR_36 v5 v6
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v7 v8
               -> case coe v2 of
                    C_whole_18 -> coe C_'8849'w_130
                    C_onlyL_24 v11
                      -> coe
                           C_'8849'LB_152
                           (coe
                              du_'8849''8343''45''8746''691'_224 (coe v7) (coe v5) (coe v11))
                    C_onlyR_30 v11
                      -> coe
                           C_'8849'RB_174
                           (coe
                              du_'8849''8343''45''8746''691'_224 (coe v8) (coe v6) (coe v11))
                    C_bothLR_36 v11 v12
                      -> coe
                           C_'8849'B_188
                           (coe
                              du_'8849''8343''45''8746''691'_224 (coe v7) (coe v5) (coe v11))
                           (coe
                              du_'8849''8343''45''8746''691'_224 (coe v8) (coe v6) (coe v12))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Expr.PathUse.PUse
d_PUse_346 a0 a1 a2 = ()
data T_PUse_346
  = C_'91''93'_350 | C__'8759'__358 (Maybe T_LU_12) T_PUse_346
-- Once.LinCore.Bridge.Expr.PathUse.zeroP
d_zeroP_366 ::
  Integer ->
  Integer -> MAlonzo.Code.Once.Spec.Context.T_Ctx_8 -> T_PUse_346
d_zeroP_366 ~v0 ~v1 v2 = du_zeroP_366 v2
du_zeroP_366 ::
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 -> T_PUse_346
du_zeroP_366 v0
  = case coe v0 of
      MAlonzo.Code.Once.Spec.Context.C_'8709'_12 -> coe C_'91''93'_350
      MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v2 v3
        -> coe
             C__'8759'__358 (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
             (coe du_zeroP_366 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Expr.PathUse.AtP
d_AtP_376 a0 a1 a2 a3 a4 = ()
data T_AtP_376 = C_here_386 | C_there_398 T_AtP_376
-- Once.LinCore.Bridge.Expr.PathUse._∪ₘ_
d__'8746''8344'__404 ::
  Integer ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  Maybe T_LU_12 -> Maybe T_LU_12 -> Maybe T_LU_12
d__'8746''8344'__404 ~v0 v1 v2 v3 = du__'8746''8344'__404 v1 v2 v3
du__'8746''8344'__404 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  Maybe T_LU_12 -> Maybe T_LU_12 -> Maybe T_LU_12
du__'8746''8344'__404 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
               -> coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe du__'8746'__58 (coe v0) (coe v3) (coe v4))
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Expr.PathUse._+ᵖ_
d__'43''7510'__420 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  T_PUse_346 -> T_PUse_346 -> T_PUse_346
d__'43''7510'__420 ~v0 ~v1 v2 v3 v4 = du__'43''7510'__420 v2 v3 v4
du__'43''7510'__420 ::
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  T_PUse_346 -> T_PUse_346 -> T_PUse_346
du__'43''7510'__420 v0 v1 v2
  = case coe v1 of
      C_'91''93'_350 -> coe seq (coe v2) (coe v1)
      C__'8759'__358 v6 v7
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v9 v10
               -> case coe v2 of
                    C__'8759'__358 v14 v15
                      -> coe
                           C__'8759'__358
                           (coe du__'8746''8344'__404 (coe v10) (coe v6) (coe v14))
                           (coe du__'43''7510'__420 (coe v9) (coe v7) (coe v15))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Expr.PathUse._⊑ₘ_
d__'8849''8344'__434 a0 a1 a2 a3 = ()
data T__'8849''8344'__434
  = C_'8849'none_442 | C_'8849'just_448 T__'8849''8343'__122
-- Once.LinCore.Bridge.Expr.PathUse._⊑ᵖ_
d__'8849''7510'__456 a0 a1 a2 a3 a4 = ()
data T__'8849''7510'__456
  = C_'91''93'_460 |
    C__'8759'__476 T__'8849''8344'__434 T__'8849''7510'__456
-- Once.LinCore.Bridge.Expr.PathUse.⊑ₘ-refl
d_'8849''8344''45'refl_484 ::
  Integer ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  Maybe T_LU_12 -> T__'8849''8344'__434
d_'8849''8344''45'refl_484 ~v0 v1 v2
  = du_'8849''8344''45'refl_484 v1 v2
du_'8849''8344''45'refl_484 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  Maybe T_LU_12 -> T__'8849''8344'__434
du_'8849''8344''45'refl_484 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             C_'8849'just_448
             (coe du_'8849''8343''45'refl_196 (coe v0) (coe v2))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe C_'8849'none_442
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Expr.PathUse.⊑ᵖ-refl
d_'8849''7510''45'refl_496 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  T_PUse_346 -> T__'8849''7510'__456
d_'8849''7510''45'refl_496 ~v0 ~v1 v2 v3
  = du_'8849''7510''45'refl_496 v2 v3
du_'8849''7510''45'refl_496 ::
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  T_PUse_346 -> T__'8849''7510'__456
du_'8849''7510''45'refl_496 v0 v1
  = case coe v1 of
      C_'91''93'_350 -> coe C_'91''93'_460
      C__'8759'__358 v5 v6
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v8 v9
               -> coe
                    C__'8759'__476 (coe du_'8849''8344''45'refl_484 (coe v9) (coe v5))
                    (coe du_'8849''7510''45'refl_496 (coe v8) (coe v6))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Expr.PathUse.⊑ₘ-∪ˡ
d_'8849''8344''45''8746''737'_510 ::
  Integer ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  Maybe T_LU_12 -> Maybe T_LU_12 -> T__'8849''8344'__434
d_'8849''8344''45''8746''737'_510 ~v0 v1 v2 v3
  = du_'8849''8344''45''8746''737'_510 v1 v2 v3
du_'8849''8344''45''8746''737'_510 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  Maybe T_LU_12 -> Maybe T_LU_12 -> T__'8849''8344'__434
du_'8849''8344''45''8746''737'_510 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
               -> coe
                    C_'8849'just_448
                    (coe du_'8849''8343''45''8746''737'_214 (coe v0) (coe v3) (coe v4))
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
               -> coe
                    C_'8849'just_448
                    (coe du_'8849''8343''45'refl_196 (coe v0) (coe v3))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe C_'8849'none_442
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Expr.PathUse.⊑ₘ-∪ʳ
d_'8849''8344''45''8746''691'_528 ::
  Integer ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  Maybe T_LU_12 -> Maybe T_LU_12 -> T__'8849''8344'__434
d_'8849''8344''45''8746''691'_528 ~v0 v1 v2 v3
  = du_'8849''8344''45''8746''691'_528 v1 v2 v3
du_'8849''8344''45''8746''691'_528 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  Maybe T_LU_12 -> Maybe T_LU_12 -> T__'8849''8344'__434
du_'8849''8344''45''8746''691'_528 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
               -> coe
                    C_'8849'just_448
                    (coe du_'8849''8343''45''8746''691'_224 (coe v0) (coe v3) (coe v4))
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
               -> coe C_'8849'none_442
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe du_'8849''8344''45'refl_484 (coe v0) (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Expr.PathUse.⊑ᵖ-+ˡ
d_'8849''7510''45''43''737'_548 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  T_PUse_346 -> T_PUse_346 -> T__'8849''7510'__456
d_'8849''7510''45''43''737'_548 ~v0 ~v1 v2 v3 v4
  = du_'8849''7510''45''43''737'_548 v2 v3 v4
du_'8849''7510''45''43''737'_548 ::
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  T_PUse_346 -> T_PUse_346 -> T__'8849''7510'__456
du_'8849''7510''45''43''737'_548 v0 v1 v2
  = case coe v1 of
      C_'91''93'_350 -> coe seq (coe v2) (coe C_'91''93'_460)
      C__'8759'__358 v6 v7
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v9 v10
               -> case coe v2 of
                    C__'8759'__358 v14 v15
                      -> coe
                           C__'8759'__476
                           (coe
                              du_'8849''8344''45''8746''737'_510 (coe v10) (coe v6) (coe v14))
                           (coe du_'8849''7510''45''43''737'_548 (coe v9) (coe v7) (coe v15))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Expr.PathUse.⊑ᵖ-+ʳ
d_'8849''7510''45''43''691'_568 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  T_PUse_346 -> T_PUse_346 -> T__'8849''7510'__456
d_'8849''7510''45''43''691'_568 ~v0 ~v1 v2 v3 v4
  = du_'8849''7510''45''43''691'_568 v2 v3 v4
du_'8849''7510''45''43''691'_568 ::
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  T_PUse_346 -> T_PUse_346 -> T__'8849''7510'__456
du_'8849''7510''45''43''691'_568 v0 v1 v2
  = case coe v1 of
      C_'91''93'_350 -> coe seq (coe v2) (coe C_'91''93'_460)
      C__'8759'__358 v6 v7
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v9 v10
               -> case coe v2 of
                    C__'8759'__358 v14 v15
                      -> coe
                           C__'8759'__476
                           (coe
                              du_'8849''8344''45''8746''691'_528 (coe v10) (coe v6) (coe v14))
                           (coe du_'8849''7510''45''43''691'_568 (coe v9) (coe v7) (coe v15))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Expr.PathUse.liveP
d_liveP_584 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 -> T_PUse_346 -> Integer
d_liveP_584 ~v0 ~v1 v2 v3 = du_liveP_584 v2 v3
du_liveP_584 ::
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 -> T_PUse_346 -> Integer
du_liveP_584 v0 v1
  = case coe v1 of
      C_'91''93'_350 -> coe (0 :: Integer)
      C__'8759'__358 v5 v6
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v8 v9
               -> case coe v5 of
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v10
                      -> coe
                           addInt (coe (1 :: Integer)) (coe du_liveP_584 (coe v8) (coe v6))
                    MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                      -> coe du_liveP_584 (coe v8) (coe v6)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Expr.PathUse._↾⁺_
d__'8638''8314'__598 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  T_PUse_346 -> MAlonzo.Code.Once.Spec.Context.T_Ctx_8
d__'8638''8314'__598 ~v0 ~v1 v2 v3 = du__'8638''8314'__598 v2 v3
du__'8638''8314'__598 ::
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  T_PUse_346 -> MAlonzo.Code.Once.Spec.Context.T_Ctx_8
du__'8638''8314'__598 v0 v1
  = case coe v0 of
      MAlonzo.Code.Once.Spec.Context.C_'8709'_12
        -> coe seq (coe v1) (coe v0)
      MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v3 v4
        -> case coe v1 of
             C__'8759'__358 v8 v9
               -> case coe v8 of
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v10
                      -> coe
                           MAlonzo.Code.Once.Spec.Context.C__'9656'__16
                           (coe du__'8638''8314'__598 (coe v3) (coe v9))
                           (coe du_rt_42 (coe v4) (coe v10))
                    MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                      -> coe du__'8638''8314'__598 (coe v3) (coe v9)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Expr.PathUse.AgreeQ
d_AgreeQ_618 a0 a1 a2 a3 = ()
data T_AgreeQ_618
  = C_ag'45'zero_624 | C_ag'45'one_628 | C_ag'45'many_632
-- Once.LinCore.Bridge.Expr.PathUse.Agree
d_Agree_640 a0 a1 a2 a3 a4 = ()
data T_Agree_640
  = C_'91''93'_644 | C__'8759'__660 T_AgreeQ_618 T_Agree_640
-- Once.LinCore.Bridge.Expr.PathUse.PC
d_PC_664 a0 a1 a2 = ()
data T_PC_664
  = C_here_670 | C_inL_678 T_PC_664 | C_inR_686 T_PC_664
-- Once.LinCore.Bridge.Expr.PathUse.snocL
d_snocL_696 ::
  Integer ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> T_PC_664 -> T_PC_664
d_snocL_696 ~v0 v1 ~v2 ~v3 v4 = du_snocL_696 v1 v4
du_snocL_696 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> T_PC_664 -> T_PC_664
du_snocL_696 v0 v1
  = case coe v1 of
      C_here_670 -> coe C_inL_678 (coe C_here_670)
      C_inL_678 v5
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v6 v7
               -> coe C_inL_678 (coe du_snocL_696 (coe v6) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      C_inR_686 v5
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v6 v7
               -> coe C_inR_686 (coe du_snocL_696 (coe v7) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Expr.PathUse.snocR
d_snocR_710 ::
  Integer ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> T_PC_664 -> T_PC_664
d_snocR_710 ~v0 v1 ~v2 ~v3 v4 = du_snocR_710 v1 v4
du_snocR_710 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> T_PC_664 -> T_PC_664
du_snocR_710 v0 v1
  = case coe v1 of
      C_here_670 -> coe C_inR_686 (coe C_here_670)
      C_inL_678 v5
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v6 v7
               -> coe C_inL_678 (coe du_snocR_710 (coe v6) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      C_inR_686 v5
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v6 v7
               -> coe C_inR_686 (coe du_snocR_710 (coe v7) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Expr.PathUse.plug
d_plug_722 ::
  Integer ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> T_PC_664 -> T_LU_12
d_plug_722 ~v0 v1 ~v2 v3 = du_plug_722 v1 v3
du_plug_722 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> T_PC_664 -> T_LU_12
du_plug_722 v0 v1
  = case coe v1 of
      C_here_670 -> coe C_whole_18
      C_inL_678 v5
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v6 v7
               -> coe C_onlyL_24 (coe du_plug_722 (coe v6) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      C_inR_686 v5
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v6 v7
               -> coe C_onlyR_30 (coe du_plug_722 (coe v7) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Expr.PathUse.pathAt
d_pathAt_736 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  MAlonzo.Code.Data.Fin.Base.T_Fin_10 -> T_LU_12 -> T_PUse_346
d_pathAt_736 ~v0 ~v1 v2 v3 v4 = du_pathAt_736 v2 v3 v4
du_pathAt_736 ::
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  MAlonzo.Code.Data.Fin.Base.T_Fin_10 -> T_LU_12 -> T_PUse_346
du_pathAt_736 v0 v1 v2
  = case coe v0 of
      MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v4 v5
        -> case coe v1 of
             MAlonzo.Code.Data.Fin.Base.C_zero_12
               -> coe
                    C__'8759'__358
                    (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2))
                    (coe du_zeroP_366 (coe v4))
             MAlonzo.Code.Data.Fin.Base.C_suc_16 v7
               -> coe
                    C__'8759'__358 (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                    (coe du_pathAt_736 (coe v4) (coe v7) (coe v2))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Expr.PathUse.⊑ₗ-trans
d_'8849''8343''45'trans_762 ::
  Integer ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  T_LU_12 ->
  T_LU_12 ->
  T_LU_12 ->
  T__'8849''8343'__122 ->
  T__'8849''8343'__122 -> T__'8849''8343'__122
d_'8849''8343''45'trans_762 ~v0 v1 v2 v3 v4 v5 v6
  = du_'8849''8343''45'trans_762 v1 v2 v3 v4 v5 v6
du_'8849''8343''45'trans_762 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  T_LU_12 ->
  T_LU_12 ->
  T_LU_12 ->
  T__'8849''8343'__122 ->
  T__'8849''8343'__122 -> T__'8849''8343'__122
du_'8849''8343''45'trans_762 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      C_'8849'w_130 -> coe C_'8849'w_130
      C_'8849'L_140 v10
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v11 v12
               -> case coe v2 of
                    C_onlyL_24 v15
                      -> case coe v3 of
                           C_onlyL_24 v18
                             -> case coe v4 of
                                  C_'8849'L_140 v23
                                    -> case coe v1 of
                                         C_onlyL_24 v26
                                           -> coe
                                                C_'8849'L_140
                                                (coe
                                                   du_'8849''8343''45'trans_762 (coe v11) (coe v26)
                                                   (coe v15) (coe v18) (coe v23) (coe v10))
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_'8849'LB_152 v11
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v12 v13
               -> case coe v2 of
                    C_onlyL_24 v16
                      -> case coe v3 of
                           C_bothLR_36 v19 v20
                             -> case coe v4 of
                                  C_'8849'L_140 v25
                                    -> case coe v1 of
                                         C_onlyL_24 v28
                                           -> coe
                                                C_'8849'LB_152
                                                (coe
                                                   du_'8849''8343''45'trans_762 (coe v12) (coe v28)
                                                   (coe v16) (coe v19) (coe v25) (coe v11))
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_'8849'R_162 v10
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v11 v12
               -> case coe v2 of
                    C_onlyR_30 v15
                      -> case coe v3 of
                           C_onlyR_30 v18
                             -> case coe v4 of
                                  C_'8849'R_162 v23
                                    -> case coe v1 of
                                         C_onlyR_30 v26
                                           -> coe
                                                C_'8849'R_162
                                                (coe
                                                   du_'8849''8343''45'trans_762 (coe v12) (coe v26)
                                                   (coe v15) (coe v18) (coe v23) (coe v10))
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_'8849'RB_174 v11
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v12 v13
               -> case coe v2 of
                    C_onlyR_30 v16
                      -> case coe v3 of
                           C_bothLR_36 v19 v20
                             -> case coe v4 of
                                  C_'8849'R_162 v25
                                    -> case coe v1 of
                                         C_onlyR_30 v28
                                           -> coe
                                                C_'8849'RB_174
                                                (coe
                                                   du_'8849''8343''45'trans_762 (coe v13) (coe v28)
                                                   (coe v16) (coe v20) (coe v25) (coe v11))
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_'8849'B_188 v12 v13
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v14 v15
               -> case coe v2 of
                    C_bothLR_36 v18 v19
                      -> case coe v3 of
                           C_bothLR_36 v22 v23
                             -> case coe v4 of
                                  C_'8849'LB_152 v29
                                    -> case coe v1 of
                                         C_onlyL_24 v32
                                           -> coe
                                                C_'8849'LB_152
                                                (coe
                                                   du_'8849''8343''45'trans_762 (coe v14) (coe v32)
                                                   (coe v18) (coe v22) (coe v29) (coe v12))
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  C_'8849'RB_174 v29
                                    -> case coe v1 of
                                         C_onlyR_30 v32
                                           -> coe
                                                C_'8849'RB_174
                                                (coe
                                                   du_'8849''8343''45'trans_762 (coe v15) (coe v32)
                                                   (coe v19) (coe v23) (coe v29) (coe v13))
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  C_'8849'B_188 v30 v31
                                    -> case coe v1 of
                                         C_bothLR_36 v34 v35
                                           -> coe
                                                C_'8849'B_188
                                                (coe
                                                   du_'8849''8343''45'trans_762 (coe v14) (coe v34)
                                                   (coe v18) (coe v22) (coe v30) (coe v12))
                                                (coe
                                                   du_'8849''8343''45'trans_762 (coe v15) (coe v35)
                                                   (coe v19) (coe v23) (coe v31) (coe v13))
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Expr.PathUse.⊑ₘ-trans
d_'8849''8344''45'trans_808 ::
  Integer ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  Maybe T_LU_12 ->
  Maybe T_LU_12 ->
  Maybe T_LU_12 ->
  T__'8849''8344'__434 ->
  T__'8849''8344'__434 -> T__'8849''8344'__434
d_'8849''8344''45'trans_808 ~v0 v1 v2 v3 v4 v5 v6
  = du_'8849''8344''45'trans_808 v1 v2 v3 v4 v5 v6
du_'8849''8344''45'trans_808 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  Maybe T_LU_12 ->
  Maybe T_LU_12 ->
  Maybe T_LU_12 ->
  T__'8849''8344'__434 ->
  T__'8849''8344'__434 -> T__'8849''8344'__434
du_'8849''8344''45'trans_808 v0 v1 v2 v3 v4 v5
  = case coe v4 of
      C_'8849'none_442 -> coe C_'8849'none_442
      C_'8849'just_448 v8
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v9
               -> case coe v2 of
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v10
                      -> case coe v5 of
                           C_'8849'just_448 v13
                             -> case coe v3 of
                                  MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v14
                                    -> coe
                                         C_'8849'just_448
                                         (coe
                                            du_'8849''8343''45'trans_762 (coe v0) (coe v9) (coe v10)
                                            (coe v14) (coe v8) (coe v13))
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Expr.PathUse.⊑ᵖ-trans
d_'8849''7510''45'trans_828 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  T_PUse_346 ->
  T_PUse_346 ->
  T_PUse_346 ->
  T__'8849''7510'__456 ->
  T__'8849''7510'__456 -> T__'8849''7510'__456
d_'8849''7510''45'trans_828 ~v0 ~v1 v2 v3 v4 v5 v6 v7
  = du_'8849''7510''45'trans_828 v2 v3 v4 v5 v6 v7
du_'8849''7510''45'trans_828 ::
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  T_PUse_346 ->
  T_PUse_346 ->
  T_PUse_346 ->
  T__'8849''7510'__456 ->
  T__'8849''7510'__456 -> T__'8849''7510'__456
du_'8849''7510''45'trans_828 v0 v1 v2 v3 v4 v5
  = case coe v4 of
      C_'91''93'_460 -> coe seq (coe v5) (coe v4)
      C__'8759'__476 v13 v14
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v16 v17
               -> case coe v1 of
                    C__'8759'__358 v21 v22
                      -> case coe v2 of
                           C__'8759'__358 v26 v27
                             -> case coe v5 of
                                  C__'8759'__476 v35 v36
                                    -> case coe v3 of
                                         C__'8759'__358 v40 v41
                                           -> coe
                                                C__'8759'__476
                                                (coe
                                                   du_'8849''8344''45'trans_808 (coe v17) (coe v21)
                                                   (coe v26) (coe v40) (coe v13) (coe v35))
                                                (coe
                                                   du_'8849''7510''45'trans_828 (coe v16) (coe v22)
                                                   (coe v27) (coe v41) (coe v14) (coe v36))
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Expr.PathUse.hdP
d_hdP_846 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> T_PUse_346 -> Maybe T_LU_12
d_hdP_846 ~v0 ~v1 ~v2 ~v3 v4 = du_hdP_846 v4
du_hdP_846 :: T_PUse_346 -> Maybe T_LU_12
du_hdP_846 v0
  = case coe v0 of
      C__'8759'__358 v4 v5 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Expr.PathUse.tlP
d_tlP_860 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> T_PUse_346 -> T_PUse_346
d_tlP_860 ~v0 ~v1 ~v2 ~v3 v4 = du_tlP_860 v4
du_tlP_860 :: T_PUse_346 -> T_PUse_346
du_tlP_860 v0
  = case coe v0 of
      C__'8759'__358 v4 v5 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Expr.PathUse.⊑ᵖ-hdw
d_'8849''7510''45'hdw_876 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  T_PUse_346 -> T__'8849''7510'__456
d_'8849''7510''45'hdw_876 ~v0 ~v1 v2 ~v3 v4
  = du_'8849''7510''45'hdw_876 v2 v4
du_'8849''7510''45'hdw_876 ::
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  T_PUse_346 -> T__'8849''7510'__456
du_'8849''7510''45'hdw_876 v0 v1
  = case coe v1 of
      C__'8759'__358 v5 v6
        -> case coe v5 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
               -> coe
                    C__'8759'__476 (coe C_'8849'just_448 (coe C_'8849'w_130))
                    (coe du_'8849''7510''45'refl_496 (coe v0) (coe v6))
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
               -> coe
                    C__'8759'__476 (coe C_'8849'none_442)
                    (coe du_'8849''7510''45'refl_496 (coe v0) (coe v6))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Expr.PathUse.⊑ᵖ-zero
d_'8849''7510''45'zero_892 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  T_PUse_346 -> T__'8849''7510'__456
d_'8849''7510''45'zero_892 ~v0 ~v1 v2 v3
  = du_'8849''7510''45'zero_892 v2 v3
du_'8849''7510''45'zero_892 ::
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  T_PUse_346 -> T__'8849''7510'__456
du_'8849''7510''45'zero_892 v0 v1
  = case coe v1 of
      C_'91''93'_350 -> coe C_'91''93'_460
      C__'8759'__358 v5 v6
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v8 v9
               -> coe
                    C__'8759'__476 (coe C_'8849'none_442)
                    (coe du_'8849''7510''45'zero_892 (coe v8) (coe v6))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Expr.PathUse.agree-zero
d_agree'45'zero_904 ::
  Integer ->
  Integer -> MAlonzo.Code.Once.Spec.Context.T_Ctx_8 -> T_Agree_640
d_agree'45'zero_904 ~v0 ~v1 v2 = du_agree'45'zero_904 v2
du_agree'45'zero_904 ::
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 -> T_Agree_640
du_agree'45'zero_904 v0
  = case coe v0 of
      MAlonzo.Code.Once.Spec.Context.C_'8709'_12 -> coe C_'91''93'_644
      MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v2 v3
        -> coe
             C__'8759'__660 (coe C_ag'45'zero_624)
             (coe du_agree'45'zero_904 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Expr.PathUse.agree-pathAt
d_agree'45'pathAt_920 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  MAlonzo.Code.Data.Fin.Base.T_Fin_10 -> T_LU_12 -> T_Agree_640
d_agree'45'pathAt_920 ~v0 ~v1 v2 v3 ~v4
  = du_agree'45'pathAt_920 v2 v3
du_agree'45'pathAt_920 ::
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  MAlonzo.Code.Data.Fin.Base.T_Fin_10 -> T_Agree_640
du_agree'45'pathAt_920 v0 v1
  = case coe v0 of
      MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v3 v4
        -> case coe v1 of
             MAlonzo.Code.Data.Fin.Base.C_zero_12
               -> coe
                    C__'8759'__660 (coe C_ag'45'one_628)
                    (coe du_agree'45'zero_904 (coe v3))
             MAlonzo.Code.Data.Fin.Base.C_suc_16 v6
               -> coe
                    C__'8759'__660 (coe C_ag'45'zero_624)
                    (coe du_agree'45'pathAt_920 (coe v3) (coe v6))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Expr.PathUse.agree-pathAt′
d_agree'45'pathAt'8242'_950 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  MAlonzo.Code.Data.Fin.Base.T_Fin_10 ->
  T_LU_12 ->
  T_LU_12 ->
  MAlonzo.Code.Once.Spec.Context.T_Usage_34 ->
  T_Agree_640 -> T_Agree_640
d_agree'45'pathAt'8242'_950 ~v0 ~v1 v2 v3 ~v4 ~v5 v6 v7
  = du_agree'45'pathAt'8242'_950 v2 v3 v6 v7
du_agree'45'pathAt'8242'_950 ::
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  MAlonzo.Code.Data.Fin.Base.T_Fin_10 ->
  MAlonzo.Code.Once.Spec.Context.T_Usage_34 ->
  T_Agree_640 -> T_Agree_640
du_agree'45'pathAt'8242'_950 v0 v1 v2 v3
  = case coe v0 of
      MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v5 v6
        -> case coe v1 of
             MAlonzo.Code.Data.Fin.Base.C_zero_12
               -> case coe v3 of
                    C__'8759'__660 v15 v16
                      -> case coe v15 of
                           C_ag'45'one_628 -> coe C__'8759'__660 (coe C_ag'45'one_628) v16
                           C_ag'45'many_632 -> coe C__'8759'__660 (coe C_ag'45'many_632) v16
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             MAlonzo.Code.Data.Fin.Base.C_suc_16 v8
               -> case coe v3 of
                    C__'8759'__660 v16 v17
                      -> case coe v2 of
                           MAlonzo.Code.Once.Spec.Context.C__'8759'__40 v19 v20
                             -> coe
                                  seq (coe v16)
                                  (coe
                                     C__'8759'__660 (coe C_ag'45'zero_624)
                                     (coe
                                        du_agree'45'pathAt'8242'_950 (coe v5) (coe v8) (coe v20)
                                        (coe v17)))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Expr.PathUse.agreeQ-+
d_agreeQ'45''43'_996 ::
  Integer ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  Maybe T_LU_12 ->
  Maybe T_LU_12 ->
  MAlonzo.Code.Once.Spec.Grade.T_Quantity_6 ->
  MAlonzo.Code.Once.Spec.Grade.T_Quantity_6 ->
  T_AgreeQ_618 -> T_AgreeQ_618 -> T_AgreeQ_618
d_agreeQ'45''43'_996 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7
  = du_agreeQ'45''43'_996 v6 v7
du_agreeQ'45''43'_996 ::
  T_AgreeQ_618 -> T_AgreeQ_618 -> T_AgreeQ_618
du_agreeQ'45''43'_996 v0 v1
  = case coe v0 of
      C_ag'45'zero_624
        -> case coe v1 of
             C_ag'45'zero_624 -> coe v1
             C_ag'45'one_628 -> coe C_ag'45'one_628
             C_ag'45'many_632 -> coe C_ag'45'many_632
             _ -> MAlonzo.RTE.mazUnreachableError
      C_ag'45'one_628
        -> case coe v1 of
             C_ag'45'zero_624 -> coe C_ag'45'one_628
             C_ag'45'one_628 -> coe C_ag'45'many_632
             C_ag'45'many_632 -> coe C_ag'45'many_632
             _ -> MAlonzo.RTE.mazUnreachableError
      C_ag'45'many_632 -> coe seq (coe v1) (coe C_ag'45'many_632)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Expr.PathUse.agree-+
d_agree'45''43'_1012 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  T_PUse_346 ->
  T_PUse_346 ->
  MAlonzo.Code.Once.Spec.Context.T_Usage_34 ->
  MAlonzo.Code.Once.Spec.Context.T_Usage_34 ->
  T_Agree_640 -> T_Agree_640 -> T_Agree_640
d_agree'45''43'_1012 ~v0 ~v1 v2 v3 v4 v5 v6 v7 v8
  = du_agree'45''43'_1012 v2 v3 v4 v5 v6 v7 v8
du_agree'45''43'_1012 ::
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  T_PUse_346 ->
  T_PUse_346 ->
  MAlonzo.Code.Once.Spec.Context.T_Usage_34 ->
  MAlonzo.Code.Once.Spec.Context.T_Usage_34 ->
  T_Agree_640 -> T_Agree_640 -> T_Agree_640
du_agree'45''43'_1012 v0 v1 v2 v3 v4 v5 v6
  = case coe v5 of
      C_'91''93'_644 -> coe seq (coe v6) (coe v5)
      C__'8759'__660 v14 v15
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v17 v18
               -> case coe v1 of
                    C__'8759'__358 v22 v23
                      -> case coe v3 of
                           MAlonzo.Code.Once.Spec.Context.C__'8759'__40 v25 v26
                             -> case coe v6 of
                                  C__'8759'__660 v34 v35
                                    -> case coe v2 of
                                         C__'8759'__358 v39 v40
                                           -> case coe v4 of
                                                MAlonzo.Code.Once.Spec.Context.C__'8759'__40 v42 v43
                                                  -> coe
                                                       C__'8759'__660
                                                       (coe
                                                          du_agreeQ'45''43'_996 (coe v14) (coe v34))
                                                       (coe
                                                          du_agree'45''43'_1012 (coe v17) (coe v23)
                                                          (coe v40) (coe v26) (coe v43) (coe v15)
                                                          (coe v35))
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Expr.PathUse.agreeQ-⊔
d_agreeQ'45''8852'_1034 ::
  Integer ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  Maybe T_LU_12 ->
  Maybe T_LU_12 ->
  MAlonzo.Code.Once.Spec.Grade.T_Quantity_6 ->
  MAlonzo.Code.Once.Spec.Grade.T_Quantity_6 ->
  T_AgreeQ_618 -> T_AgreeQ_618 -> T_AgreeQ_618
d_agreeQ'45''8852'_1034 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7
  = du_agreeQ'45''8852'_1034 v6 v7
du_agreeQ'45''8852'_1034 ::
  T_AgreeQ_618 -> T_AgreeQ_618 -> T_AgreeQ_618
du_agreeQ'45''8852'_1034 v0 v1
  = case coe v0 of
      C_ag'45'zero_624
        -> case coe v1 of
             C_ag'45'zero_624 -> coe v1
             C_ag'45'one_628 -> coe C_ag'45'one_628
             C_ag'45'many_632 -> coe C_ag'45'many_632
             _ -> MAlonzo.RTE.mazUnreachableError
      C_ag'45'one_628
        -> case coe v1 of
             C_ag'45'zero_624 -> coe C_ag'45'one_628
             C_ag'45'one_628 -> coe C_ag'45'one_628
             C_ag'45'many_632 -> coe C_ag'45'many_632
             _ -> MAlonzo.RTE.mazUnreachableError
      C_ag'45'many_632 -> coe seq (coe v1) (coe C_ag'45'many_632)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Expr.PathUse.agree-⊔
d_agree'45''8852'_1050 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  T_PUse_346 ->
  T_PUse_346 ->
  MAlonzo.Code.Once.Spec.Context.T_Usage_34 ->
  MAlonzo.Code.Once.Spec.Context.T_Usage_34 ->
  T_Agree_640 -> T_Agree_640 -> T_Agree_640
d_agree'45''8852'_1050 ~v0 ~v1 v2 v3 v4 v5 v6 v7 v8
  = du_agree'45''8852'_1050 v2 v3 v4 v5 v6 v7 v8
du_agree'45''8852'_1050 ::
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  T_PUse_346 ->
  T_PUse_346 ->
  MAlonzo.Code.Once.Spec.Context.T_Usage_34 ->
  MAlonzo.Code.Once.Spec.Context.T_Usage_34 ->
  T_Agree_640 -> T_Agree_640 -> T_Agree_640
du_agree'45''8852'_1050 v0 v1 v2 v3 v4 v5 v6
  = case coe v5 of
      C_'91''93'_644 -> coe seq (coe v6) (coe v5)
      C__'8759'__660 v14 v15
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v17 v18
               -> case coe v1 of
                    C__'8759'__358 v22 v23
                      -> case coe v3 of
                           MAlonzo.Code.Once.Spec.Context.C__'8759'__40 v25 v26
                             -> case coe v6 of
                                  C__'8759'__660 v34 v35
                                    -> case coe v2 of
                                         C__'8759'__358 v39 v40
                                           -> case coe v4 of
                                                MAlonzo.Code.Once.Spec.Context.C__'8759'__40 v42 v43
                                                  -> coe
                                                       C__'8759'__660
                                                       (coe
                                                          du_agreeQ'45''8852'_1034 (coe v14)
                                                          (coe v34))
                                                       (coe
                                                          du_agree'45''8852'_1050 (coe v17)
                                                          (coe v23) (coe v40) (coe v26) (coe v43)
                                                          (coe v15) (coe v35))
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Expr.PathUse.agree-*One
d_agree'45''42'One_1070 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  T_PUse_346 ->
  MAlonzo.Code.Once.Spec.Context.T_Usage_34 ->
  T_Agree_640 -> T_Agree_640
d_agree'45''42'One_1070 ~v0 ~v1 v2 v3 v4 v5
  = du_agree'45''42'One_1070 v2 v3 v4 v5
du_agree'45''42'One_1070 ::
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  T_PUse_346 ->
  MAlonzo.Code.Once.Spec.Context.T_Usage_34 ->
  T_Agree_640 -> T_Agree_640
du_agree'45''42'One_1070 v0 v1 v2 v3
  = case coe v3 of
      C_'91''93'_644 -> coe v3
      C__'8759'__660 v11 v12
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v14 v15
               -> case coe v1 of
                    C__'8759'__358 v19 v20
                      -> case coe v2 of
                           MAlonzo.Code.Once.Spec.Context.C__'8759'__40 v22 v23
                             -> case coe v11 of
                                  C_ag'45'zero_624
                                    -> coe
                                         C__'8759'__660 v11
                                         (coe
                                            du_agree'45''42'One_1070 (coe v14) (coe v20) (coe v23)
                                            (coe v12))
                                  C_ag'45'one_628
                                    -> coe
                                         C__'8759'__660 (coe C_ag'45'one_628)
                                         (coe
                                            du_agree'45''42'One_1070 (coe v14) (coe v20) (coe v23)
                                            (coe v12))
                                  C_ag'45'many_632
                                    -> coe
                                         C__'8759'__660 (coe C_ag'45'many_632)
                                         (coe
                                            du_agree'45''42'One_1070 (coe v14) (coe v20) (coe v23)
                                            (coe v12))
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Expr.PathUse.agree-*Many
d_agree'45''42'Many_1088 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  T_PUse_346 ->
  MAlonzo.Code.Once.Spec.Context.T_Usage_34 ->
  T_Agree_640 -> T_Agree_640
d_agree'45''42'Many_1088 ~v0 ~v1 v2 v3 v4 v5
  = du_agree'45''42'Many_1088 v2 v3 v4 v5
du_agree'45''42'Many_1088 ::
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  T_PUse_346 ->
  MAlonzo.Code.Once.Spec.Context.T_Usage_34 ->
  T_Agree_640 -> T_Agree_640
du_agree'45''42'Many_1088 v0 v1 v2 v3
  = case coe v3 of
      C_'91''93'_644 -> coe v3
      C__'8759'__660 v11 v12
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v14 v15
               -> case coe v1 of
                    C__'8759'__358 v19 v20
                      -> case coe v2 of
                           MAlonzo.Code.Once.Spec.Context.C__'8759'__40 v22 v23
                             -> case coe v11 of
                                  C_ag'45'zero_624
                                    -> coe
                                         C__'8759'__660 v11
                                         (coe
                                            du_agree'45''42'Many_1088 (coe v14) (coe v20) (coe v23)
                                            (coe v12))
                                  C_ag'45'one_628
                                    -> coe
                                         C__'8759'__660 (coe C_ag'45'many_632)
                                         (coe
                                            du_agree'45''42'Many_1088 (coe v14) (coe v20) (coe v23)
                                            (coe v12))
                                  C_ag'45'many_632
                                    -> coe
                                         C__'8759'__660 (coe C_ag'45'many_632)
                                         (coe
                                            du_agree'45''42'Many_1088 (coe v14) (coe v20) (coe v23)
                                            (coe v12))
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Expr.PathUse.agree-tl
d_agree'45'tl_1110 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  T_PUse_346 ->
  MAlonzo.Code.Once.Spec.Grade.T_Quantity_6 ->
  MAlonzo.Code.Once.Spec.Context.T_Usage_34 ->
  T_Agree_640 -> T_Agree_640
d_agree'45'tl_1110 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7
  = du_agree'45'tl_1110 v7
du_agree'45'tl_1110 :: T_Agree_640 -> T_Agree_640
du_agree'45'tl_1110 v0
  = case coe v0 of
      C__'8759'__660 v8 v9 -> coe v9
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Expr.PathUse.agree-hd0
d_agree'45'hd0_1128 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  T_PUse_346 ->
  MAlonzo.Code.Once.Spec.Context.T_Usage_34 ->
  T_Agree_640 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_agree'45'hd0_1128 = erased
-- Once.LinCore.Bridge.Expr.PathUse.zero-+ᵖ
d_zero'45''43''7510'_1140 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  T_PUse_346 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_zero'45''43''7510'_1140 = erased
