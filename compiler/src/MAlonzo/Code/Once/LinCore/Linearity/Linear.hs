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

module MAlonzo.Code.Once.LinCore.Linearity.Linear where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Agda.Builtin.String
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Once.LinCore.Bridge.Expr.PathUse
import qualified MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate
import qualified MAlonzo.Code.Once.LinCore.Bridge.IR.Translate
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.Linearity.CopyFree
import qualified MAlonzo.Code.Once.Spec.Context
import qualified MAlonzo.Code.Once.Spec.Core.Derived
import qualified MAlonzo.Code.Once.Spec.Grade
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Theory
import qualified MAlonzo.Code.Once.Spec.Type
import qualified MAlonzo.Code.Once.Surface.Map
import qualified MAlonzo.Code.Once.Surface.Syntax

-- Once.LinCore.Linearity.Linear._.Kd
d_Kd_1 a0 = ()
-- Once.LinCore.Linearity.Linear._.LTy
d_LTy_14 a0 = ()
-- Once.LinCore.Linearity.Linear._.Arm
d_Arm_52 a0 a1 a2 a3 a4 a5 a6 = ()
-- Once.LinCore.Linearity.Linear._.CP
d_CP_54 a0 a1 a2 a3 a4 a5 a6 = ()
-- Once.LinCore.Linearity.Linear._.IsPj
d_IsPj_56 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.Linearity.Linear.Site
d_Site_118 :: MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> ()
d_Site_118 = erased
-- Once.LinCore.Linearity.Linear.site
d_site_120 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_site_120 ~v0 v1 v2 = du_site_120 v1 v2
du_site_120 ::
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_site_120 v0 v1
  = case coe v1 of
      [] -> coe v1
      (:) v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v0) (coe v1))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Linearity.Linear.sharedIxP
d_sharedIxP_134 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  MAlonzo.Code.Once.LinCore.Bridge.Expr.PathUse.T_PUse_346 ->
  MAlonzo.Code.Once.LinCore.Bridge.Expr.PathUse.T_PUse_346 ->
  [Integer]
d_sharedIxP_134 v0 v1 ~v2 v3 v4 v5
  = du_sharedIxP_134 v0 v1 v3 v4 v5
du_sharedIxP_134 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  MAlonzo.Code.Once.LinCore.Bridge.Expr.PathUse.T_PUse_346 ->
  MAlonzo.Code.Once.LinCore.Bridge.Expr.PathUse.T_PUse_346 ->
  [Integer]
du_sharedIxP_134 v0 v1 v2 v3 v4
  = case coe v3 of
      MAlonzo.Code.Once.LinCore.Bridge.Expr.PathUse.C_'91''93'_350
        -> coe
             seq (coe v4) (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.Bridge.Expr.PathUse.C__'8759'__358 v8 v9
        -> case coe v2 of
             MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v11 v12
               -> case coe v8 of
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v13
                      -> case coe v4 of
                           MAlonzo.Code.Once.LinCore.Bridge.Expr.PathUse.C__'8759'__358 v17 v18
                             -> case coe v17 of
                                  MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v19
                                    -> coe
                                         MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                         (coe
                                            MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.d_ovl'63'_4014
                                               (coe v0) (coe v1) (coe v12) (coe v13) (coe v19))
                                            (coe
                                               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                               (coe (0 :: Integer))
                                               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                                            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                                         (coe
                                            MAlonzo.Code.Data.List.Base.du_map_22
                                            (coe (\ v20 -> addInt (coe (1 :: Integer)) (coe v20)))
                                            (coe
                                               du_sharedIxP_134 (coe v0) (coe v1) (coe v11) (coe v9)
                                               (coe v18)))
                                  MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                                    -> coe
                                         MAlonzo.Code.Data.List.Base.du_map_22
                                         (coe (\ v19 -> addInt (coe (1 :: Integer)) (coe v19)))
                                         (coe
                                            du_sharedIxP_134 (coe v0) (coe v1) (coe v11) (coe v9)
                                            (coe v18))
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                      -> case coe v4 of
                           MAlonzo.Code.Once.LinCore.Bridge.Expr.PathUse.C__'8759'__358 v16 v17
                             -> coe
                                  MAlonzo.Code.Data.List.Base.du_map_22
                                  (coe (\ v18 -> addInt (coe (1 :: Integer)) (coe v18)))
                                  (coe
                                     du_sharedIxP_134 (coe v0) (coe v1) (coe v11) (coe v9)
                                     (coe v17))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Linearity.Linear.capIxP
d_capIxP_162 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  MAlonzo.Code.Once.LinCore.Bridge.Expr.PathUse.T_PUse_346 ->
  [Integer]
d_capIxP_162 ~v0 ~v1 ~v2 v3 v4 = du_capIxP_162 v3 v4
du_capIxP_162 ::
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  MAlonzo.Code.Once.LinCore.Bridge.Expr.PathUse.T_PUse_346 ->
  [Integer]
du_capIxP_162 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.Bridge.Expr.PathUse.C_'91''93'_350
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.Bridge.Expr.PathUse.C__'8759'__358 v5 v6
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v8 v9
               -> case coe v5 of
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v10
                      -> coe
                           MAlonzo.Code.Data.List.Base.du__'43''43'__32
                           (coe
                              MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                              (coe
                                 MAlonzo.Code.Data.Bool.Base.d_not_22
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_flat'63'_3846
                                    (coe
                                       MAlonzo.Code.Once.LinCore.Bridge.Expr.PathUse.du_rt_42
                                       (coe v9) (coe v10))))
                              (coe
                                 MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe (0 :: Integer))
                                 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                              (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                           (coe
                              MAlonzo.Code.Data.List.Base.du_map_22
                              (coe (\ v11 -> addInt (coe (1 :: Integer)) (coe v11)))
                              (coe du_capIxP_162 (coe v8) (coe v6)))
                    MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                      -> coe
                           MAlonzo.Code.Data.List.Base.du_map_22
                           (coe (\ v10 -> addInt (coe (1 :: Integer)) (coe v10)))
                           (coe du_capIxP_162 (coe v8) (coe v6))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Linearity.Linear.splitSiteP
d_splitSiteP_176 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Once.LinCore.Bridge.Expr.PathUse.T_PUse_346 ->
  MAlonzo.Code.Once.LinCore.Bridge.Expr.PathUse.T_PUse_346 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_splitSiteP_176 v0 v1 ~v2 v3 v4 v5 v6
  = du_splitSiteP_176 v0 v1 v3 v4 v5 v6
du_splitSiteP_176 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Once.LinCore.Bridge.Expr.PathUse.T_PUse_346 ->
  MAlonzo.Code.Once.LinCore.Bridge.Expr.PathUse.T_PUse_346 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_splitSiteP_176 v0 v1 v2 v3 v4 v5
  = coe
      du_site_120 (coe v3)
      (coe du_sharedIxP_134 (coe v0) (coe v1) (coe v2) (coe v4) (coe v5))
-- Once.LinCore.Linearity.Linear.isJust
d_isJust_186 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () -> Maybe AgdaAny -> Bool
d_isJust_186 ~v0 ~v1 v2 = du_isJust_186 v2
du_isJust_186 :: Maybe AgdaAny -> Bool
du_isJust_186 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Linearity.Linear._.ov
d_ov_204 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Surface.Map.T_Map_8 ->
  MAlonzo.Code.Once.Surface.Map.T_Map_8 ->
  MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.T_IsPj_5742 ->
  MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.T_IsPj_5742 -> Bool
d_ov_204 ~v0 ~v1 v2 v3 v4 ~v5 ~v6 v7 v8 = du_ov_204 v2 v3 v4 v7 v8
du_ov_204 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.T_IsPj_5742 ->
  MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.T_IsPj_5742 -> Bool
du_ov_204 v0 v1 v2 v3 v4
  = case coe v3 of
      MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.C_pj'45'id_5748
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.C_pj'45'id_5748
               -> coe
                    MAlonzo.Code.Data.Bool.Base.d_not_22
                    (coe
                       MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_flat'63'_3846
                       (coe v0))
             MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.C_pj'45'fst_5754
               -> coe
                    MAlonzo.Code.Data.Bool.Base.d_not_22
                    (coe
                       MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_flat'63'_3846
                       (coe v2))
             MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.C_pj'45'snd_5760
               -> coe
                    MAlonzo.Code.Data.Bool.Base.d_not_22
                    (coe
                       MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_flat'63'_3846
                       (coe v2))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.C_pj'45'fst_5754
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.C_pj'45'id_5748
               -> coe
                    MAlonzo.Code.Data.Bool.Base.d_not_22
                    (coe
                       MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_flat'63'_3846
                       (coe v1))
             MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.C_pj'45'fst_5754
               -> coe
                    MAlonzo.Code.Data.Bool.Base.d_not_22
                    (coe
                       MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_flat'63'_3846
                       (coe v1))
             MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.C_pj'45'snd_5760
               -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.C_pj'45'snd_5760
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.C_pj'45'id_5748
               -> coe
                    MAlonzo.Code.Data.Bool.Base.d_not_22
                    (coe
                       MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_flat'63'_3846
                       (coe v1))
             MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.C_pj'45'fst_5754
               -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.C_pj'45'snd_5760
               -> coe
                    MAlonzo.Code.Data.Bool.Base.d_not_22
                    (coe
                       MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_flat'63'_3846
                       (coe v1))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Linearity.Linear._.armK
d_armK_240 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  MAlonzo.Code.Once.Spec.Context.T_Usage_34 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Grade.T_ArrowKind_80 ->
  MAlonzo.Code.Once.Surface.Syntax.T_Expr_10 ->
  Maybe MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.T_Arm_5826 ->
  (MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Surface.Map.T_Map_8 ->
   MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.T_IsPj_5742 ->
   Bool) ->
  Bool
d_armK_240 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 ~v7 v8 v9 v10
  = du_armK_240 v5 v6 v8 v9 v10
du_armK_240 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Surface.Syntax.T_Expr_10 ->
  Maybe MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.T_Arm_5826 ->
  (MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Surface.Map.T_Map_8 ->
   MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.T_IsPj_5742 ->
   Bool) ->
  Bool
du_armK_240 v0 v1 v2 v3 v4
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
        -> case coe v5 of
             MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.C_arm'45'map_5840 v9
               -> case coe v9 of
                    MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.C_pjl_5798 v14
                      -> case coe v2 of
                           MAlonzo.Code.Once.Surface.Syntax.C_lift'45'morphism_276 v20
                             -> coe v4 v1 v20 v14
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.C_arm'45'comp_5858 v14
               -> case coe v2 of
                    MAlonzo.Code.Once.Surface.Syntax.C_comp''_306 v17 v18 v20 v23 v24
                      -> case coe v14 of
                           MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.C_pjl_5798 v29
                             -> case coe v24 of
                                  MAlonzo.Code.Once.Surface.Syntax.C_lift'45'morphism_276 v35
                                    -> coe v4 v20 v35 v29
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             v4 v0 (coe MAlonzo.Code.Once.Surface.Map.C_mp'45'id_14)
             (coe
                MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.C_pj'45'id_5748)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Linearity.Linear._.cloSite
d_cloSite_274 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  MAlonzo.Code.Once.LinCore.Bridge.Expr.PathUse.T_PUse_346 ->
  MAlonzo.Code.Once.Spec.Grade.T_Quantity_6 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_cloSite_274 ~v0 v1 ~v2 ~v3 v4 v5 ~v6 v7 v8
  = du_cloSite_274 v1 v4 v5 v7 v8
du_cloSite_274 ::
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool) ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  MAlonzo.Code.Once.LinCore.Bridge.Expr.PathUse.T_PUse_346 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_cloSite_274 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe MAlonzo.Code.Data.Bool.Base.d_not_22 (coe v3)) (coe v0 v4))
      (coe
         du_site_120
         (coe
            ("a closure consumes its captures and the program calls closures of its type lent"
             ::
             Data.Text.Text))
         (coe du_capIxP_162 (coe v1) (coe v2)))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
-- Once.LinCore.Linearity.Linear._.appSite
d_appSite_302 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  MAlonzo.Code.Once.Spec.Context.T_Usage_34 ->
  MAlonzo.Code.Once.Spec.Context.T_Usage_34 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Surface.Syntax.T_Expr_10 ->
  MAlonzo.Code.Once.Surface.Syntax.T_Expr_10 ->
  Maybe MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.T_CP_5280 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_appSite_302 v0 ~v1 v2 ~v3 v4 ~v5 ~v6 v7 v8 v9 v10 v11
  = du_appSite_302 v0 v2 v4 v7 v8 v9 v10 v11
du_appSite_302 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Surface.Syntax.T_Expr_10 ->
  MAlonzo.Code.Once.Surface.Syntax.T_Expr_10 ->
  Maybe MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.T_CP_5280 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_appSite_302 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                du_isJust_186
                (coe
                   MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_rdo'63'_4140
                   (coe v0) (coe v1) (coe v2) (coe v3)
                   (coe
                      MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_pu_4330 (coe v2)
                      (coe
                         MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 (coe v3)
                         (coe
                            MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                            (coe MAlonzo.Code.Once.Spec.Grade.C_Many_12)
                            (coe
                               MAlonzo.Code.Once.Spec.Grade.C_fin_42
                               (coe MAlonzo.Code.Once.Spec.Grade.C_pure'7584'_36)))
                         (coe v4))
                      (coe v5))
                   (coe
                      MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_pu_4330 (coe v2)
                      (coe v3) (coe v6))
                   (coe v6)))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             (coe
                du_splitSiteP_176 (coe v0) (coe v1) (coe v2)
                (coe ("a case combinator and its argument" :: Data.Text.Text))
                (coe
                   MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_pu_4330 (coe v2)
                   (coe
                      MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 (coe v3)
                      (coe
                         MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                         (coe MAlonzo.Code.Once.Spec.Grade.C_Many_12)
                         (coe
                            MAlonzo.Code.Once.Spec.Grade.C_fin_42
                            (coe MAlonzo.Code.Once.Spec.Grade.C_pure'7584'_36)))
                      (coe v4))
                   (coe v5))
                (coe
                   MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_pu_4330 (coe v2)
                   (coe v3) (coe v6)))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                (coe
                   MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                   (coe
                      du_isJust_186
                      (coe
                         MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_pth'63'_3540
                         (coe v5)))
                   (coe
                      du_isJust_186
                      (coe
                         MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_rdx'63'_4178
                         (coe v0) (coe v1) (coe v2) (coe v3)
                         (coe
                            MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_pu_4330 (coe v2)
                            (coe
                               MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 (coe v3)
                               (coe
                                  MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                                  (coe MAlonzo.Code.Once.Spec.Grade.C_Many_12)
                                  (coe
                                     MAlonzo.Code.Once.Spec.Grade.C_fin_42
                                     (coe MAlonzo.Code.Once.Spec.Grade.C_pure'7584'_36)))
                               (coe v4))
                            (coe v5))
                         (coe
                            MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_pu_4330 (coe v2)
                            (coe v3) (coe v6))
                         (coe v6))))
                (coe
                   du_isJust_186
                   (coe
                      MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_rdx'63'_4178
                      (coe v0) (coe v1) (coe v2)
                      (coe
                         MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 (coe v3)
                         (coe
                            MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                            (coe MAlonzo.Code.Once.Spec.Grade.C_Many_12)
                            (coe
                               MAlonzo.Code.Once.Spec.Grade.C_fin_42
                               (coe MAlonzo.Code.Once.Spec.Grade.C_pure'7584'_36)))
                         (coe v4))
                      (coe
                         MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_pu_4330 (coe v2)
                         (coe v3) (coe v6))
                      (coe
                         MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_pu_4330 (coe v2)
                         (coe
                            MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 (coe v3)
                            (coe
                               MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                               (coe MAlonzo.Code.Once.Spec.Grade.C_Many_12)
                               (coe
                                  MAlonzo.Code.Once.Spec.Grade.C_fin_42
                                  (coe MAlonzo.Code.Once.Spec.Grade.C_pure'7584'_36)))
                            (coe v4))
                         (coe v5))
                      (coe v5))))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             (coe
                du_splitSiteP_176 (coe v0) (coe v1) (coe v2)
                (coe
                   ("the function and the argument of an application"
                    ::
                    Data.Text.Text))
                (coe
                   MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_pu_4330 (coe v2)
                   (coe
                      MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 (coe v3)
                      (coe
                         MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                         (coe MAlonzo.Code.Once.Spec.Grade.C_Many_12)
                         (coe
                            MAlonzo.Code.Once.Spec.Grade.C_fin_42
                            (coe MAlonzo.Code.Once.Spec.Grade.C_pure'7584'_36)))
                      (coe v4))
                   (coe v5))
                (coe
                   MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_pu_4330 (coe v2)
                   (coe v3) (coe v6)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Linearity.Linear._.heldSite
d_heldSite_312 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool) ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_heldSite_312 ~v0 v1 v2 v3 = du_heldSite_312 v1 v2 v3
du_heldSite_312 ::
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool) ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_heldSite_312 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44 (coe v0 v2)
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1)
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
-- Once.LinCore.Linearity.Linear._.nuSite
d_nuSite_318 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_nuSite_318 ~v0 ~v1 v2 = du_nuSite_318 v2
du_nuSite_318 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_nuSite_318 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_Nu_194 v2
           -> coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe
                   MAlonzo.Code.Once.LinCore.Linearity.CopyFree.du_coCopies_790
                   (coe v2))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                      (coe
                         ("an unfold whose layer branches: each observation copies its coalgebra"
                          ::
                          Data.Text.Text))
                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         _ -> coe v1)
-- Once.LinCore.Linearity.Linear._.mapSite
d_mapSite_328 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Surface.Map.T_Map_8 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_mapSite_328 v0 v1 v2 v3 ~v4 v5 = du_mapSite_328 v0 v1 v2 v3 v5
du_mapSite_328 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Surface.Map.T_Map_8 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_mapSite_328 v0 v1 v2 v3 v4
  = let v5 = coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16 in
    coe
      (case coe v4 of
         MAlonzo.Code.Once.Surface.Map.C_mp'45'apply_54
           -> case coe v3 of
                MAlonzo.Code.Once.Spec.Type.C__'42'__22 v9 v10
                  -> case coe v9 of
                       MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 v11 v12 v13
                         -> case coe v12 of
                              MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90 v14 v15
                                -> case coe v15 of
                                     MAlonzo.Code.Once.Spec.Grade.C_fin_42 v16
                                       -> case coe v16 of
                                            MAlonzo.Code.Once.Spec.Grade.C_act'7584'_38
                                              -> coe
                                                   du_heldSite_312 (coe v1)
                                                   (coe
                                                      ("an action suspended over a closure, called lent"
                                                       ::
                                                       Data.Text.Text))
                                                   (coe
                                                      MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.d_ty_882
                                                      (coe v0) (coe v2)
                                                      (coe
                                                         MAlonzo.Code.Once.Spec.Core.Derived.du_𝕋_10
                                                         (coe v15) (coe v13)))
                                            _ -> coe v5
                                     MAlonzo.Code.Once.Spec.Grade.C_eff_44
                                       -> coe
                                            du_heldSite_312 (coe v1)
                                            (coe
                                               ("an action suspended over a closure, called lent"
                                                ::
                                                Data.Text.Text))
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.d_ty_882
                                               (coe v0) (coe v2)
                                               (coe
                                                  MAlonzo.Code.Once.Spec.Core.Derived.du_𝕋_10
                                                  (coe v15) (coe v13)))
                                     _ -> MAlonzo.RTE.mazUnreachableError
                              _ -> MAlonzo.RTE.mazUnreachableError
                       _ -> coe v5
                _ -> coe v5
         MAlonzo.Code.Once.Surface.Map.C_mp'45'Out_68 v6 v9
           -> case coe v3 of
                MAlonzo.Code.Once.Spec.Type.C_ν_30 v10 v11
                  -> case coe v11 of
                       MAlonzo.Code.Once.Spec.Grade.C_act'7584'_38
                         -> coe
                              du_heldSite_312 (coe v1)
                              (coe
                                 ("an unfolding suspended over its stream, called lent"
                                  ::
                                  Data.Text.Text))
                              (coe
                                 MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.d_ty_882 (coe v0)
                                 (coe v2)
                                 (coe
                                    MAlonzo.Code.Once.Spec.Core.Derived.du_𝕋_10
                                    (coe MAlonzo.Code.Once.Spec.Grade.C_fin_42 (coe v11))
                                    (coe
                                       MAlonzo.Code.Once.Spec.Type.du_'10214'_'10215'F_50 (coe v10)
                                       (coe v3))))
                       _ -> coe v5
                _ -> coe v5
         _ -> coe v5)
-- Once.LinCore.Linearity.Linear._.sitesFn
d_sitesFn_350 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  MAlonzo.Code.Once.Spec.Context.T_Usage_34 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Surface.Syntax.T_Expr_10 ->
  Maybe MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.T_CP_5280 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_sitesFn_350 v0 v1 v2 v3 v4 ~v5 v6 v7 v8 v9
  = du_sitesFn_350 v0 v1 v2 v3 v4 v6 v7 v8 v9
du_sitesFn_350 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Surface.Syntax.T_Expr_10 ->
  Maybe MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.T_CP_5280 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_sitesFn_350 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = case coe v8 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v9
        -> coe
             seq (coe v9)
             (case coe v5 of
                MAlonzo.Code.Once.Spec.Type.C__'43'__24 v10 v11
                  -> case coe v7 of
                       MAlonzo.Code.Once.Surface.Syntax.C_copair''_324 v14 v15 v20 v21
                         -> coe
                              MAlonzo.Code.Data.List.Base.du__'43''43'__32
                              (coe
                                 du_sites_362 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                 (coe
                                    MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 (coe v10)
                                    (coe
                                       MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                                       (coe MAlonzo.Code.Once.Spec.Grade.C_Many_12)
                                       (coe
                                          MAlonzo.Code.Once.Spec.Grade.C_fin_42
                                          (coe MAlonzo.Code.Once.Spec.Grade.C_pure'7584'_36)))
                                    (coe v6))
                                 (coe v20))
                              (coe
                                 du_sites_362 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                 (coe
                                    MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 (coe v11)
                                    (coe
                                       MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                                       (coe MAlonzo.Code.Once.Spec.Grade.C_Many_12)
                                       (coe
                                          MAlonzo.Code.Once.Spec.Grade.C_fin_42
                                          (coe MAlonzo.Code.Once.Spec.Grade.C_pure'7584'_36)))
                                    (coe v6))
                                 (coe v21))
                       _ -> MAlonzo.RTE.mazUnreachableError
                _ -> MAlonzo.RTE.mazUnreachableError)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             du_sites_362 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
             (coe
                MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 (coe v5)
                (coe
                   MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                   (coe MAlonzo.Code.Once.Spec.Grade.C_Many_12)
                   (coe
                      MAlonzo.Code.Once.Spec.Grade.C_fin_42
                      (coe MAlonzo.Code.Once.Spec.Grade.C_pure'7584'_36)))
                (coe v6))
             (coe v7)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Linearity.Linear._.sites
d_sites_362 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  MAlonzo.Code.Once.Spec.Context.T_Usage_34 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Surface.Syntax.T_Expr_10 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_sites_362 v0 v1 v2 v3 v4 ~v5 v6 v7
  = du_sites_362 v0 v1 v2 v3 v4 v6 v7
du_sites_362 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Surface.Syntax.T_Expr_10 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_sites_362 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Once.Surface.Syntax.C_var_20 v9
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.Surface.Syntax.C_lam_38 v10 v16
        -> case coe v5 of
             MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 v17 v18 v19
               -> case coe v10 of
                    MAlonzo.Code.Once.Spec.Grade.C_Zero_8
                      -> coe
                           MAlonzo.Code.Data.List.Base.du__'43''43'__32
                           (coe
                              du_sites_362 (coe v0) (coe v1) (coe v2)
                              (coe addInt (coe (1 :: Integer)) (coe v3))
                              (coe MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v4 v17) (coe v19)
                              (coe v16))
                           (coe
                              du_cloSite_274 (coe v1) (coe v4)
                              (coe
                                 MAlonzo.Code.Once.LinCore.Bridge.Expr.PathUse.du_tlP_860
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_pu_4330
                                    (coe MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v4 v17)
                                    (coe v19) (coe v16)))
                              (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
                              (coe
                                 MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.d_ty_882 (coe v0)
                                 (coe v2) (coe v5)))
                    MAlonzo.Code.Once.Spec.Grade.C_One_10
                      -> coe
                           MAlonzo.Code.Data.List.Base.du__'43''43'__32
                           (coe
                              du_sites_362 (coe v0) (coe v1) (coe v2)
                              (coe addInt (coe (1 :: Integer)) (coe v3))
                              (coe MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v4 v17) (coe v19)
                              (coe v16))
                           (coe
                              du_cloSite_274 (coe v1) (coe v4)
                              (coe
                                 MAlonzo.Code.Once.LinCore.Bridge.Expr.PathUse.du_tlP_860
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_pu_4330
                                    (coe MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v4 v17)
                                    (coe v19) (coe v16)))
                              (coe
                                 du_isJust_186
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_rdl'63'_4204
                                    (coe v0) (coe v2) (coe v4) (coe v19)
                                    (coe
                                       MAlonzo.Code.Once.LinCore.Bridge.Expr.PathUse.du_tlP_860
                                       (coe
                                          MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_pu_4330
                                          (coe MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v4 v17)
                                          (coe v19) (coe v16)))
                                    (coe v16)))
                              (coe
                                 MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.d_ty_882 (coe v0)
                                 (coe v2) (coe v5)))
                    MAlonzo.Code.Once.Spec.Grade.C_Many_12
                      -> coe
                           MAlonzo.Code.Data.List.Base.du__'43''43'__32
                           (coe
                              du_sites_362 (coe v0) (coe v1) (coe v2)
                              (coe addInt (coe (1 :: Integer)) (coe v3))
                              (coe MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v4 v17) (coe v19)
                              (coe v16))
                           (coe
                              du_cloSite_274 (coe v1) (coe v4)
                              (coe
                                 MAlonzo.Code.Once.LinCore.Bridge.Expr.PathUse.du_tlP_860
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_pu_4330
                                    (coe MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v4 v17)
                                    (coe v19) (coe v16)))
                              (coe
                                 du_isJust_186
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_rdl'63'_4204
                                    (coe v0) (coe v2) (coe v4) (coe v19)
                                    (coe
                                       MAlonzo.Code.Once.LinCore.Bridge.Expr.PathUse.du_tlP_860
                                       (coe
                                          MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_pu_4330
                                          (coe MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v4 v17)
                                          (coe v19) (coe v16)))
                                    (coe v16)))
                              (coe
                                 MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.d_ty_882 (coe v0)
                                 (coe v2) (coe v5)))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Surface.Syntax.C_app_54 v9 v10 v11 v13 v14 v15
        -> case coe v13 of
             MAlonzo.Code.Once.Spec.Grade.C_Zero_8
               -> coe
                    du_sites_362 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                    (coe
                       MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 (coe v11)
                       (coe
                          MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90 (coe v13)
                          (coe
                             MAlonzo.Code.Once.Spec.Grade.C_fin_42
                             (coe MAlonzo.Code.Once.Spec.Grade.C_pure'7584'_36)))
                       (coe v5))
                    (coe v14)
             MAlonzo.Code.Once.Spec.Grade.C_One_10
               -> coe
                    MAlonzo.Code.Data.List.Base.du__'43''43'__32
                    (coe
                       du_sites_362 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                       (coe
                          MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 (coe v11)
                          (coe
                             MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90 (coe v13)
                             (coe
                                MAlonzo.Code.Once.Spec.Grade.C_fin_42
                                (coe MAlonzo.Code.Once.Spec.Grade.C_pure'7584'_36)))
                          (coe v5))
                       (coe v14))
                    (coe
                       MAlonzo.Code.Data.List.Base.du__'43''43'__32
                       (coe
                          du_sites_362 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v11)
                          (coe v15))
                       (coe
                          du_splitSiteP_176 (coe v0) (coe v2) (coe v4)
                          (coe
                             ("the function and the argument of an application"
                              ::
                              Data.Text.Text))
                          (coe
                             MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_pu_4330 (coe v4)
                             (coe
                                MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 (coe v11)
                                (coe
                                   MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90 (coe v13)
                                   (coe
                                      MAlonzo.Code.Once.Spec.Grade.C_fin_42
                                      (coe MAlonzo.Code.Once.Spec.Grade.C_pure'7584'_36)))
                                (coe v5))
                             (coe v14))
                          (coe
                             MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_pu_4330 (coe v4)
                             (coe v11) (coe v15))))
             MAlonzo.Code.Once.Spec.Grade.C_Many_12
               -> coe
                    MAlonzo.Code.Data.List.Base.du__'43''43'__32
                    (coe
                       du_sitesFn_350 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                       (coe v11) (coe v5) (coe v14)
                       (coe
                          MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_cp'63'_5730
                          (coe v0) (coe v2) (coe v3) (coe v4)
                          (coe
                             MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 (coe v11)
                             (coe
                                MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90 (coe v13)
                                (coe
                                   MAlonzo.Code.Once.Spec.Grade.C_fin_42
                                   (coe MAlonzo.Code.Once.Spec.Grade.C_pure'7584'_36)))
                             (coe v5))
                          (coe v14)))
                    (coe
                       MAlonzo.Code.Data.List.Base.du__'43''43'__32
                       (coe
                          du_sites_362 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v11)
                          (coe v15))
                       (coe
                          du_appSite_302 (coe v0) (coe v2) (coe v4) (coe v11) (coe v5)
                          (coe v14) (coe v15)
                          (coe
                             MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_cp'63'_5730
                             (coe v0) (coe v2) (coe v3) (coe v4)
                             (coe
                                MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 (coe v11)
                                (coe
                                   MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90 (coe v13)
                                   (coe
                                      MAlonzo.Code.Once.Spec.Grade.C_fin_42
                                      (coe MAlonzo.Code.Once.Spec.Grade.C_pure'7584'_36)))
                                (coe v5))
                             (coe v14))))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Surface.Syntax.C_effApp_74 v9 v10 v11 v13 v15 v16 v17
        -> case coe v5 of
             MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 v18 v19 v20
               -> case coe v19 of
                    MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90 v21 v22
                      -> case coe v13 of
                           MAlonzo.Code.Once.Spec.Grade.C_Zero_8
                             -> coe
                                  MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                  (coe
                                     du_sites_362 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                     (coe
                                        MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 (coe v11)
                                        (coe
                                           MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90 (coe v13)
                                           (coe v22))
                                        (coe v20))
                                     (coe v16))
                                  (coe
                                     du_cloSite_274 (coe v1) (coe v4)
                                     (coe
                                        MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_pu_4330
                                        (coe v4)
                                        (coe
                                           MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26
                                           (coe v11)
                                           (coe
                                              MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90 (coe v13)
                                              (coe v22))
                                           (coe v20))
                                        (coe v16))
                                     (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
                                     (coe
                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192
                                        (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_many_156)
                                        (coe
                                           MAlonzo.Code.Once.LinCore.Bridge.IR.Translate.du_grade_1004
                                           (coe v22))
                                        (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                        (coe
                                           MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.d_ty_882
                                           (coe v0) (coe v2) (coe v20))))
                           MAlonzo.Code.Once.Spec.Grade.C_One_10
                             -> coe
                                  MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                  (coe
                                     du_sites_362 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                     (coe
                                        MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 (coe v11)
                                        (coe
                                           MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90 (coe v13)
                                           (coe v22))
                                        (coe v20))
                                     (coe v16))
                                  (coe
                                     MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                     (coe
                                        du_sites_362 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                        (coe v11) (coe v17))
                                     (coe
                                        MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                        (coe
                                           du_splitSiteP_176 (coe v0) (coe v2) (coe v4)
                                           (coe
                                              ("the function and the argument of a suspended application"
                                               ::
                                               Data.Text.Text))
                                           (coe
                                              MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_pu_4330
                                              (coe v4)
                                              (coe
                                                 MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26
                                                 (coe v11)
                                                 (coe
                                                    MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                                                    (coe v13) (coe v22))
                                                 (coe v20))
                                              (coe v16))
                                           (coe
                                              MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_pu_4330
                                              (coe v4) (coe v11) (coe v17)))
                                        (coe
                                           du_cloSite_274 (coe v1) (coe v4)
                                           (coe
                                              MAlonzo.Code.Once.LinCore.Bridge.Expr.PathUse.du__'43''7510'__420
                                              (coe v4)
                                              (coe
                                                 MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_pu_4330
                                                 (coe v4)
                                                 (coe
                                                    MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26
                                                    (coe v11)
                                                    (coe
                                                       MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                                                       (coe v13) (coe v22))
                                                    (coe v20))
                                                 (coe v16))
                                              (coe
                                                 MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_pu_4330
                                                 (coe v4) (coe v11) (coe v17)))
                                           (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
                                           (coe
                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192
                                              (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_many_156)
                                              (coe
                                                 MAlonzo.Code.Once.LinCore.Bridge.IR.Translate.du_grade_1004
                                                 (coe v22))
                                              (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                              (coe
                                                 MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.d_ty_882
                                                 (coe v0) (coe v2) (coe v20))))))
                           MAlonzo.Code.Once.Spec.Grade.C_Many_12
                             -> coe
                                  MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                  (coe
                                     du_sites_362 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                     (coe
                                        MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 (coe v11)
                                        (coe
                                           MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90 (coe v13)
                                           (coe v22))
                                        (coe v20))
                                     (coe v16))
                                  (coe
                                     MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                     (coe
                                        du_sites_362 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                        (coe v11) (coe v17))
                                     (coe
                                        MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                        (coe
                                           du_splitSiteP_176 (coe v0) (coe v2) (coe v4)
                                           (coe
                                              ("the function and the argument of a suspended application"
                                               ::
                                               Data.Text.Text))
                                           (coe
                                              MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_pu_4330
                                              (coe v4)
                                              (coe
                                                 MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26
                                                 (coe v11)
                                                 (coe
                                                    MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                                                    (coe v13) (coe v22))
                                                 (coe v20))
                                              (coe v16))
                                           (coe
                                              MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_pu_4330
                                              (coe v4) (coe v11) (coe v17)))
                                        (coe
                                           du_cloSite_274 (coe v1) (coe v4)
                                           (coe
                                              MAlonzo.Code.Once.LinCore.Bridge.Expr.PathUse.du__'43''7510'__420
                                              (coe v4)
                                              (coe
                                                 MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_pu_4330
                                                 (coe v4)
                                                 (coe
                                                    MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26
                                                    (coe v11)
                                                    (coe
                                                       MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                                                       (coe v13) (coe v22))
                                                    (coe v20))
                                                 (coe v16))
                                              (coe
                                                 MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_pu_4330
                                                 (coe v4) (coe v11) (coe v17)))
                                           (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
                                           (coe
                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192
                                              (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_many_156)
                                              (coe
                                                 MAlonzo.Code.Once.LinCore.Bridge.IR.Translate.du_grade_1004
                                                 (coe v22))
                                              (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                              (coe
                                                 MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.d_ty_882
                                                 (coe v0) (coe v2) (coe v20))))))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Surface.Syntax.C_pair_88 v9 v10 v13 v14
        -> case coe v5 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v15 v16
               -> coe
                    MAlonzo.Code.Data.List.Base.du__'43''43'__32
                    (coe
                       du_sites_362 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v15)
                       (coe v13))
                    (coe
                       MAlonzo.Code.Data.List.Base.du__'43''43'__32
                       (coe
                          du_sites_362 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v16)
                          (coe v14))
                       (coe
                          MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                          (coe
                             du_isJust_186
                             (coe
                                MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_pairRd'63'_5712
                                (coe v0) (coe v2) (coe v4) (coe v15) (coe v16) (coe v13)
                                (coe v14)))
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                          (coe
                             du_splitSiteP_176 (coe v0) (coe v2) (coe v4)
                             (coe ("the two components of a pair" :: Data.Text.Text))
                             (coe
                                MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_pu_4330 (coe v4)
                                (coe v15) (coe v13))
                             (coe
                                MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_pu_4330 (coe v4)
                                (coe v16) (coe v14)))))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Surface.Syntax.C_fst''_100 v11 v12
        -> coe
             du_sites_362 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
             (coe MAlonzo.Code.Once.Spec.Type.C__'42'__22 (coe v5) (coe v11))
             (coe v12)
      MAlonzo.Code.Once.Surface.Syntax.C_snd''_112 v10 v12
        -> coe
             du_sites_362 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
             (coe MAlonzo.Code.Once.Spec.Type.C__'42'__22 (coe v10) (coe v5))
             (coe v12)
      MAlonzo.Code.Once.Surface.Syntax.C_inl''_124 v12
        -> case coe v5 of
             MAlonzo.Code.Once.Spec.Type.C__'43'__24 v13 v14
               -> coe
                    du_sites_362 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v13)
                    (coe v12)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Surface.Syntax.C_inr''_136 v12
        -> case coe v5 of
             MAlonzo.Code.Once.Spec.Type.C__'43'__24 v13 v14
               -> coe
                    du_sites_362 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v14)
                    (coe v12)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Surface.Syntax.C_case''_158 v9 v10 v11 v12 v13 v14 v15 v17 v18 v19
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                du_sites_362 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe MAlonzo.Code.Once.Spec.Type.C__'43'__24 (coe v14) (coe v15))
                (coe v17))
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32
                (coe
                   du_sites_362 (coe v0) (coe v1) (coe v2)
                   (coe addInt (coe (1 :: Integer)) (coe v3))
                   (coe MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v4 v14) (coe v5)
                   (coe v18))
                (coe
                   MAlonzo.Code.Data.List.Base.du__'43''43'__32
                   (coe
                      du_sites_362 (coe v0) (coe v1) (coe v2)
                      (coe addInt (coe (1 :: Integer)) (coe v3))
                      (coe MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v4 v15) (coe v5)
                      (coe v19))
                   (coe
                      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                      (coe
                         du_isJust_186
                         (coe
                            MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_rdo'63'_4140
                            (coe v0) (coe v2) (coe v4)
                            (coe MAlonzo.Code.Once.Spec.Type.C__'43'__24 (coe v14) (coe v15))
                            (coe
                               MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_pu_4330 (coe v4)
                               (coe MAlonzo.Code.Once.Spec.Type.C__'43'__24 (coe v14) (coe v15))
                               (coe v17))
                            (coe
                               MAlonzo.Code.Once.LinCore.Bridge.Expr.PathUse.du__'43''7510'__420
                               (coe v4)
                               (coe
                                  MAlonzo.Code.Once.LinCore.Bridge.Expr.PathUse.du_tlP_860
                                  (coe
                                     MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_pu_4330
                                     (coe MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v4 v14)
                                     (coe v5) (coe v18)))
                               (coe
                                  MAlonzo.Code.Once.LinCore.Bridge.Expr.PathUse.du_tlP_860
                                  (coe
                                     MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_pu_4330
                                     (coe MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v4 v15)
                                     (coe v5) (coe v19))))
                            (coe v17)))
                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                      (coe
                         du_splitSiteP_176 (coe v0) (coe v2) (coe v4)
                         (coe ("a case's scrutinee and its arms" :: Data.Text.Text))
                         (coe
                            MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_pu_4330 (coe v4)
                            (coe MAlonzo.Code.Once.Spec.Type.C__'43'__24 (coe v14) (coe v15))
                            (coe v17))
                         (coe
                            MAlonzo.Code.Once.LinCore.Bridge.Expr.PathUse.du__'43''7510'__420
                            (coe v4)
                            (coe
                               MAlonzo.Code.Once.LinCore.Bridge.Expr.PathUse.du_tlP_860
                               (coe
                                  MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_pu_4330
                                  (coe MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v4 v14) (coe v5)
                                  (coe v18)))
                            (coe
                               MAlonzo.Code.Once.LinCore.Bridge.Expr.PathUse.du_tlP_860
                               (coe
                                  MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_pu_4330
                                  (coe MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v4 v15) (coe v5)
                                  (coe v19))))))))
      MAlonzo.Code.Once.Surface.Syntax.C_unit_164
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.Surface.Syntax.C_absurd_174 v11
        -> coe
             du_sites_362 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
             (coe MAlonzo.Code.Once.Spec.Type.C_Void_20) (coe v11)
      MAlonzo.Code.Once.Surface.Syntax.C_let''_190 v9 v10 v11 v12 v14 v15
        -> case coe v11 of
             MAlonzo.Code.Once.Spec.Grade.C_Zero_8
               -> coe
                    du_sites_362 (coe v0) (coe v1) (coe v2)
                    (coe addInt (coe (1 :: Integer)) (coe v3))
                    (coe MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v4 v12) (coe v5)
                    (coe v15)
             MAlonzo.Code.Once.Spec.Grade.C_One_10
               -> coe
                    MAlonzo.Code.Data.List.Base.du__'43''43'__32
                    (coe
                       du_sites_362 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v12)
                       (coe v14))
                    (coe
                       MAlonzo.Code.Data.List.Base.du__'43''43'__32
                       (coe
                          du_sites_362 (coe v0) (coe v1) (coe v2)
                          (coe addInt (coe (1 :: Integer)) (coe v3))
                          (coe MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v4 v12) (coe v5)
                          (coe v15))
                       (coe
                          du_splitSiteP_176 (coe v0) (coe v2) (coe v4)
                          (coe ("a let's body and its binding" :: Data.Text.Text))
                          (coe
                             MAlonzo.Code.Once.LinCore.Bridge.Expr.PathUse.du_tlP_860
                             (coe
                                MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_pu_4330
                                (coe MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v4 v12) (coe v5)
                                (coe v15)))
                          (coe
                             MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_pu_4330 (coe v4)
                             (coe v12) (coe v14))))
             MAlonzo.Code.Once.Spec.Grade.C_Many_12
               -> coe
                    MAlonzo.Code.Data.List.Base.du__'43''43'__32
                    (coe
                       du_sites_362 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v12)
                       (coe v14))
                    (coe
                       MAlonzo.Code.Data.List.Base.du__'43''43'__32
                       (coe
                          du_sites_362 (coe v0) (coe v1) (coe v2)
                          (coe addInt (coe (1 :: Integer)) (coe v3))
                          (coe MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v4 v12) (coe v5)
                          (coe v15))
                       (coe
                          du_splitSiteP_176 (coe v0) (coe v2) (coe v4)
                          (coe ("a let's body and its binding" :: Data.Text.Text))
                          (coe
                             MAlonzo.Code.Once.LinCore.Bridge.Expr.PathUse.du_tlP_860
                             (coe
                                MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_pu_4330
                                (coe MAlonzo.Code.Once.Spec.Context.C__'9656'__16 v4 v12) (coe v5)
                                (coe v15)))
                          (coe
                             MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_pu_4330 (coe v4)
                             (coe v12) (coe v14))))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Surface.Syntax.C_int_196 v9
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.Surface.Syntax.C_float_204 v9
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.Surface.Syntax.C_num_218 v10 v11 v12 v13 v14 v15
        -> coe
             du_sites_362 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
             (coe
                MAlonzo.Code.Once.Spec.Theory.du_symDom_86 (coe v10) (coe v12))
             (coe v15)
      MAlonzo.Code.Once.Surface.Syntax.C_coerce_230 v10 v12 v13
        -> coe
             du_sites_362 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v10)
             (coe v13)
      MAlonzo.Code.Once.Surface.Syntax.C_sigOp_238 v9 v10 v11
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.Surface.Syntax.C_closure_246 v10
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.Surface.Syntax.C_poly_256 v9
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.Surface.Syntax.C_closed_264 v10
        -> coe
             du_sites_362 (coe v0) (coe v1) (coe v2) (coe (0 :: Integer))
             (coe MAlonzo.Code.Once.Spec.Context.C_'8709'_12) (coe v5) (coe v10)
      MAlonzo.Code.Once.Surface.Syntax.C_lift'45'morphism_276 v12
        -> case coe v5 of
             MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 v13 v14 v15
               -> coe
                    du_mapSite_328 (coe v0) (coe v1) (coe v2) (coe v13) (coe v12)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Surface.Syntax.C_morph'45'app_288 v9 v10 v12 v13
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                du_sites_362 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v10)
                (coe v13))
             (coe du_mapSite_328 (coe v0) (coe v1) (coe v2) (coe v10) (coe v12))
      MAlonzo.Code.Once.Surface.Syntax.C_comp''_306 v9 v10 v12 v15 v16
        -> case coe v5 of
             MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 v17 v18 v19
               -> case coe v18 of
                    MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90 v20 v21
                      -> coe
                           MAlonzo.Code.Data.List.Base.du__'43''43'__32
                           (coe
                              du_sites_362 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                              (coe
                                 MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 (coe v12)
                                 (coe
                                    MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                                    (coe MAlonzo.Code.Once.Spec.Grade.C_Many_12) (coe v21))
                                 (coe v19))
                              (coe v15))
                           (coe
                              MAlonzo.Code.Data.List.Base.du__'43''43'__32
                              (coe
                                 du_sites_362 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                 (coe
                                    MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 (coe v17)
                                    (coe
                                       MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                                       (coe MAlonzo.Code.Once.Spec.Grade.C_Many_12) (coe v21))
                                    (coe v12))
                                 (coe v16))
                              (coe
                                 du_splitSiteP_176 (coe v0) (coe v2) (coe v4)
                                 (coe ("the two closures of a composition" :: Data.Text.Text))
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_pu_4330
                                    (coe v4)
                                    (coe
                                       MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 (coe v12)
                                       (coe
                                          MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                                          (coe MAlonzo.Code.Once.Spec.Grade.C_Many_12) (coe v21))
                                       (coe v19))
                                    (coe v15))
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_pu_4330
                                    (coe v4)
                                    (coe
                                       MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 (coe v17)
                                       (coe
                                          MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                                          (coe MAlonzo.Code.Once.Spec.Grade.C_Many_12) (coe v21))
                                       (coe v12))
                                    (coe v16))))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Surface.Syntax.C_copair''_324 v9 v10 v15 v16
        -> case coe v5 of
             MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 v17 v18 v19
               -> case coe v17 of
                    MAlonzo.Code.Once.Spec.Type.C__'43'__24 v20 v21
                      -> case coe v18 of
                           MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90 v22 v23
                             -> coe
                                  MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                  (coe
                                     du_sites_362 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                     (coe
                                        MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 (coe v20)
                                        (coe
                                           MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                                           (coe MAlonzo.Code.Once.Spec.Grade.C_Many_12) (coe v23))
                                        (coe v19))
                                     (coe v15))
                                  (coe
                                     MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                     (coe
                                        du_sites_362 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                        (coe
                                           MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26
                                           (coe v21)
                                           (coe
                                              MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                                              (coe MAlonzo.Code.Once.Spec.Grade.C_Many_12)
                                              (coe v23))
                                           (coe v19))
                                        (coe v16))
                                     (coe
                                        du_splitSiteP_176 (coe v0) (coe v2) (coe v4)
                                        (coe
                                           ("the two arms of a case combinator" :: Data.Text.Text))
                                        (coe
                                           MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_pu_4330
                                           (coe v4)
                                           (coe
                                              MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26
                                              (coe v20)
                                              (coe
                                                 MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                                                 (coe MAlonzo.Code.Once.Spec.Grade.C_Many_12)
                                                 (coe v23))
                                              (coe v19))
                                           (coe v15))
                                        (coe
                                           MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_pu_4330
                                           (coe v4)
                                           (coe
                                              MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26
                                              (coe v21)
                                              (coe
                                                 MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                                                 (coe MAlonzo.Code.Once.Spec.Grade.C_Many_12)
                                                 (coe v23))
                                              (coe v19))
                                           (coe v16))))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Surface.Syntax.C_fork''_342 v9 v10 v15 v16
        -> case coe v5 of
             MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 v17 v18 v19
               -> case coe v18 of
                    MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90 v20 v21
                      -> case coe v19 of
                           MAlonzo.Code.Once.Spec.Type.C__'42'__22 v22 v23
                             -> coe
                                  MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                  (coe
                                     du_sites_362 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                     (coe
                                        MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 (coe v17)
                                        (coe
                                           MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                                           (coe MAlonzo.Code.Once.Spec.Grade.C_Many_12) (coe v21))
                                        (coe v22))
                                     (coe v15))
                                  (coe
                                     MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                     (coe
                                        du_sites_362 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                        (coe
                                           MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26
                                           (coe v17)
                                           (coe
                                              MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                                              (coe MAlonzo.Code.Once.Spec.Grade.C_Many_12)
                                              (coe v21))
                                           (coe v23))
                                        (coe v16))
                                     (coe
                                        MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                        (coe
                                           du_splitSiteP_176 (coe v0) (coe v2) (coe v4)
                                           (coe ("the two arms of a fork" :: Data.Text.Text))
                                           (coe
                                              MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_pu_4330
                                              (coe v4)
                                              (coe
                                                 MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26
                                                 (coe v17)
                                                 (coe
                                                    MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                                                    (coe MAlonzo.Code.Once.Spec.Grade.C_Many_12)
                                                    (coe v21))
                                                 (coe v22))
                                              (coe v15))
                                           (coe
                                              MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_pu_4330
                                              (coe v4)
                                              (coe
                                                 MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26
                                                 (coe v17)
                                                 (coe
                                                    MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                                                    (coe MAlonzo.Code.Once.Spec.Grade.C_Many_12)
                                                    (coe v21))
                                                 (coe v23))
                                              (coe v16)))
                                        (coe
                                           MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                           (coe
                                              du_armK_240 (coe v17) (coe v22) (coe v15)
                                              (coe
                                                 MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_arm'63'_5872
                                                 (coe
                                                    MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26
                                                    (coe v17)
                                                    (coe
                                                       MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                                                       (coe MAlonzo.Code.Once.Spec.Grade.C_Many_12)
                                                       (coe v21))
                                                    (coe v22))
                                                 (coe v15))
                                              (coe
                                                 (\ v24 v25 v26 ->
                                                    coe
                                                      du_armK_240 (coe v17) (coe v23) (coe v16)
                                                      (coe
                                                         MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_arm'63'_5872
                                                         (coe
                                                            MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26
                                                            (coe v17)
                                                            (coe
                                                               MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                                                               (coe
                                                                  MAlonzo.Code.Once.Spec.Grade.C_Many_12)
                                                               (coe v21))
                                                            (coe v23))
                                                         (coe v16))
                                                      (coe
                                                         (\ v27 v28 ->
                                                            coe
                                                              du_ov_204 (coe v17) (coe v24)
                                                              (coe v27) (coe v26))))))
                                           (coe
                                              MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                              (coe
                                                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                 (coe
                                                    ("a fork's two arms take overlapping parts of its argument"
                                                     ::
                                                     Data.Text.Text))
                                                 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                                              (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                                           (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Surface.Syntax.C_curry''_360 v15
        -> case coe v5 of
             MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 v16 v17 v18
               -> case coe v17 of
                    MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90 v19 v20
                      -> case coe v18 of
                           MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 v21 v22 v23
                             -> case coe v22 of
                                  MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90 v24 v25
                                    -> coe
                                         MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                         (coe
                                            du_sites_362 (coe v0) (coe v1) (coe v2) (coe v3)
                                            (coe v4)
                                            (coe
                                               MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26
                                               (coe
                                                  MAlonzo.Code.Once.Spec.Type.C__'42'__22 (coe v16)
                                                  (coe v21))
                                               (coe
                                                  MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                                                  (coe MAlonzo.Code.Once.Spec.Grade.C_Many_12)
                                                  (coe v25))
                                               (coe v23))
                                            (coe v15))
                                         (coe
                                            MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                            (coe
                                               du_heldSite_312 (coe v1)
                                               (coe
                                                  ("a curried closure over its function, called lent"
                                                   ::
                                                   Data.Text.Text))
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.d_ty_882
                                                  (coe v0) (coe v2)
                                                  (coe
                                                     MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26
                                                     (coe v16)
                                                     (coe
                                                        MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                                                        (coe MAlonzo.Code.Once.Spec.Grade.C_Many_12)
                                                        (coe v20))
                                                     (coe
                                                        MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26
                                                        (coe v21)
                                                        (coe
                                                           MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                                                           (coe
                                                              MAlonzo.Code.Once.Spec.Grade.C_Many_12)
                                                           (coe v25))
                                                        (coe v23)))))
                                            (coe
                                               du_heldSite_312 (coe v1)
                                               (coe
                                                  ("a curried closure over its function and first argument, called lent"
                                                   ::
                                                   Data.Text.Text))
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.d_ty_882
                                                  (coe v0) (coe v2)
                                                  (coe
                                                     MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26
                                                     (coe v21)
                                                     (coe
                                                        MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                                                        (coe MAlonzo.Code.Once.Spec.Grade.C_Many_12)
                                                        (coe v25))
                                                     (coe v23)))))
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Surface.Syntax.C_cata_378 v9 v11 v14 v15 v16
        -> case coe v5 of
             MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 v17 v18 v19
               -> case coe v17 of
                    MAlonzo.Code.Once.Spec.Type.C_μ_28 v20
                      -> case coe v18 of
                           MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90 v21 v22
                             -> coe
                                  du_sites_362 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                  (coe
                                     MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26
                                     (coe
                                        MAlonzo.Code.Once.Spec.Type.du_'10214'_'10215'F_50 (coe v20)
                                        (coe v19))
                                     (coe
                                        MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                                        (coe MAlonzo.Code.Once.Spec.Grade.C_Many_12) (coe v22))
                                     (coe v19))
                                  (coe v16)
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Surface.Syntax.C_ana_396 v9 v11 v15 v16
        -> case coe v5 of
             MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 v17 v18 v19
               -> case coe v18 of
                    MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90 v20 v21
                      -> case coe v19 of
                           MAlonzo.Code.Once.Spec.Type.C_ν_30 v22 v23
                             -> coe
                                  MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                  (coe
                                     du_sites_362 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                     (coe
                                        MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 (coe v17)
                                        (coe
                                           MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                                           (coe MAlonzo.Code.Once.Spec.Grade.C_Many_12)
                                           (coe MAlonzo.Code.Once.Spec.Grade.C_fin_42 (coe v23)))
                                        (coe
                                           MAlonzo.Code.Once.Spec.Type.du_'10214'_'10215'F_50
                                           (coe v22) (coe v17)))
                                     (coe v16))
                                  (coe
                                     MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                     (coe
                                        du_heldSite_312 (coe v1)
                                        (coe
                                           ("an unfold over its coalgebra, called lent"
                                            ::
                                            Data.Text.Text))
                                        (coe
                                           MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.d_ty_882
                                           (coe v0) (coe v2)
                                           (coe
                                              MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26
                                              (coe v17)
                                              (coe
                                                 MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                                                 (coe MAlonzo.Code.Once.Spec.Grade.C_Many_12)
                                                 (coe v21))
                                              (coe v19))))
                                     (coe
                                        du_nuSite_318
                                        (coe
                                           MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.d_ty_882
                                           (coe v0) (coe v2) (coe v19))))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Surface.Syntax.C_loop_408 v9 v12
        -> case coe v5 of
             MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 v13 v14 v15
               -> coe
                    du_sites_362 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                    (coe
                       MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 (coe v13)
                       (coe
                          MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                          (coe MAlonzo.Code.Once.Spec.Grade.C_Many_12)
                          (coe
                             MAlonzo.Code.Once.Spec.Grade.C_fin_42
                             (coe MAlonzo.Code.Once.Spec.Grade.C_act'7584'_38)))
                       (coe MAlonzo.Code.Once.Spec.Type.C__'43'__24 (coe v15) (coe v13)))
                    (coe v12)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Linearity.Linear._.linear?
d_linear'63'_556 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  MAlonzo.Code.Once.Spec.Context.T_Usage_34 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Surface.Syntax.T_Expr_10 -> Bool
d_linear'63'_556 v0 v1 v2 v3 v4 ~v5 v6 v7
  = du_linear'63'_556 v0 v1 v2 v3 v4 v6 v7
du_linear'63'_556 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Surface.Syntax.T_Expr_10 -> Bool
du_linear'63'_556 v0 v1 v2 v3 v4 v5 v6
  = coe
      du_nullL_564
      (coe
         du_sites_362 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
         (coe v6))
-- Once.LinCore.Linearity.Linear._._.nullL
d_nullL_564 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  MAlonzo.Code.Once.Spec.Context.T_Usage_34 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Surface.Syntax.T_Expr_10 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
d_nullL_564 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 = du_nullL_564 v8
du_nullL_564 :: [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
du_nullL_564 v0
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      (:) v1 v2 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
