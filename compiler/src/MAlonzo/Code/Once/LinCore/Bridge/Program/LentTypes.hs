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

module MAlonzo.Code.Once.LinCore.Bridge.Program.LentTypes where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.List.Relation.Unary.Any
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.Core.TypeEquality
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.Bridge.Program.LentTypes._.Kd
d_Kd_64 a0 = ()
-- Once.LinCore.Bridge.Program.LentTypes._.LTy
d_LTy_78 a0 = ()
-- Once.LinCore.Bridge.Program.LentTypes._.Own
d_Own_98 a0 a1 a2 a3 a4 a5 = ()
-- Once.LinCore.Bridge.Program.LentTypes._.Tm
d_Tm_108 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.Bridge.Program.LentTypes.Fact
d_Fact_782 :: MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> ()
d_Fact_782 = erased
-- Once.LinCore.Bridge.Program.LentTypes.under
d_under_784 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_under_784 ~v0 v1 v2 = du_under_784 v1 v2
du_under_784 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_under_784 v0 v1
  = case coe v1 of
      [] -> coe v1
      (:) v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v0)) (coe v2))
             (coe du_under_784 (coe v0) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Program.LentTypes.shallow
d_shallow_802 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_shallow_802 ~v0 ~v1 v2 v3 v4 v5 = du_shallow_802 v2 v3 v4 v5
du_shallow_802 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
du_shallow_802 v0 v1 v2 v3
  = let v4 = coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16 in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v6 v9 v10
           -> coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32
                (coe du_shallow_802 (coe v0) (coe v6) (coe v2) (coe v9))
                (coe du_shallow_802 (coe v0) (coe v1) (coe v6) (coe v10))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v10 v11
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v12 v13
                  -> case coe v2 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v14 v15
                         -> coe
                              MAlonzo.Code.Data.List.Base.du__'43''43'__32
                              (coe du_shallow_802 (coe v0) (coe v12) (coe v14) (coe v10))
                              (coe du_shallow_802 (coe v0) (coe v13) (coe v15) (coe v11))
                       _ -> coe v4
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v9 v10
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v11 v12
                  -> coe
                       MAlonzo.Code.Data.List.Base.du__'43''43'__32
                       (coe du_shallow_802 (coe v0) (coe v11) (coe v2) (coe v9))
                       (coe du_shallow_802 (coe v0) (coe v12) (coe v2) (coe v10))
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lend_1044 v9
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v10 v11
                  -> case coe v2 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v12 v13
                         -> coe
                              du_shallow_802
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v0)
                                 (coe v10))
                              (coe v11) (coe v13) (coe v9)
                       _ -> coe v4
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v8
           -> coe
                du_shallow_802
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v1)
                (coe v2) (coe v8)
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062 v9
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v10 v11
                  -> coe du_shallow_802 (coe v10) (coe v1) (coe v2) (coe v9)
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072 v9
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v10 v11
                  -> coe du_shallow_802 (coe v11) (coe v1) (coe v2) (coe v9)
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcaseE_1082 v9 v10
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v11 v12
                  -> coe
                       MAlonzo.Code.Data.List.Base.du__'43''43'__32
                       (coe du_shallow_802 (coe v11) (coe v1) (coe v2) (coe v9))
                       (coe du_shallow_802 (coe v12) (coe v1) (coe v2) (coe v10))
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_bout_1090 v8
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v9
                  -> coe
                       du_shallow_802
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v9)
                          (coe v0))
                       (coe v1) (coe v2) (coe v8)
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_bev_1152
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v8 v9 v10 v11
                  -> coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192
                          (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_many_156) (coe v9)
                          (coe v1) (coe v2))
                       (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212 v8 v9
           -> coe
                du_shallow_802 (coe v0) (coe v1)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v2)
                   (coe v1))
                (coe v8)
         _ -> coe v4)
-- Once.LinCore.Bridge.Program.LentTypes.shallowO
d_shallowO_848 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Own_2088 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_shallowO_848 ~v0 ~v1 v2 v3 v4 v5 v6
  = du_shallowO_848 v2 v3 v4 v5 v6
du_shallowO_848 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Own_2088 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
du_shallowO_848 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_o'45'bg_2100
        -> coe du_shallow_802 (coe v0) (coe v1) (coe v2) (coe v3)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_o'45'ev_2108
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_o'45'fst_2120 v10
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v11 v12
               -> case coe v3 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062 v17
                      -> coe
                           du_shallowO_848 (coe v11) (coe v1) (coe v2) (coe v17) (coe v10)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_o'45'snd_2132 v10
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v11 v12
               -> case coe v3 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072 v17
                      -> coe
                           du_shallowO_848 (coe v12) (coe v1) (coe v2) (coe v17) (coe v10)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_o'45'split_2148 v12 v13
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v14 v15
               -> case coe v3 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v17 v20 v21
                      -> case coe v20 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062 v26
                             -> case coe v21 of
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072 v31
                                    -> coe
                                         MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                         (coe
                                            du_shallowO_848 (coe v14) (coe v17) (coe v2) (coe v26)
                                            (coe v12))
                                         (coe
                                            du_shallowO_848 (coe v15) (coe v1) (coe v17) (coe v31)
                                            (coe v13))
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_o'45'case_2162 v11 v12
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v13 v14
               -> case coe v3 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v19 v20
                      -> coe
                           MAlonzo.Code.Data.List.Base.du__'43''43'__32
                           (coe
                              du_shallowO_848 (coe v0) (coe v13) (coe v2) (coe v19) (coe v11))
                           (coe
                              du_shallowO_848 (coe v0) (coe v14) (coe v2) (coe v20) (coe v12))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_o'45'fork_2184 v15 v16
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v17 v18
               -> case coe v2 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v19 v20
                      -> case coe v3 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v22 v25 v26
                             -> case coe v22 of
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v27 v28
                                    -> case coe v25 of
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v34 v35
                                           -> case coe v34 of
                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062 v40
                                                  -> case coe v35 of
                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072 v45
                                                         -> coe
                                                              MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                                              (coe
                                                                 du_shallowO_848 (coe v17) (coe v27)
                                                                 (coe v19) (coe v40) (coe v15))
                                                              (coe
                                                                 MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                                                 (coe
                                                                    du_shallowO_848 (coe v18)
                                                                    (coe v28) (coe v20) (coe v45)
                                                                    (coe v16))
                                                                 (coe
                                                                    du_shallow_802 (coe v0) (coe v1)
                                                                    (coe v22) (coe v26)))
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_o'45'lift_2198 v11
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v13 v16 v17
               -> case coe v16 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v21
                      -> coe
                           MAlonzo.Code.Data.List.Base.du__'43''43'__32
                           (coe
                              du_shallow_802
                              (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v13)
                              (coe v2) (coe v21))
                           (coe
                              du_shallowO_848 (coe v0) (coe v1) (coe v13) (coe v17) (coe v11))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_o'45'pre_2212 v11
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v13 v16 v17
               -> case coe v17 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v21
                      -> coe
                           MAlonzo.Code.Data.List.Base.du__'43''43'__32
                           (coe
                              du_shallowO_848 (coe v0) (coe v13) (coe v2) (coe v16) (coe v11))
                           (coe
                              du_shallow_802
                              (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v1)
                              (coe v13) (coe v21))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Program.LentTypes.elemT
d_elemT_898 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] -> Bool
d_elemT_898 ~v0 v1 v2 = du_elemT_898 v1 v2
du_elemT_898 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] -> Bool
du_elemT_898 v0 v1
  = case coe v1 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8744'__30
             (coe
                MAlonzo.Code.Once.LinCore.Core.TypeEquality.du_eqT_1156 (coe v0)
                (coe v2))
             (coe du_elemT_898 (coe v0) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Program.LentTypes.holds
d_holds_908 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] -> Bool
d_holds_908 ~v0 v1 v2 = du_holds_908 v1 v2
du_holds_908 ::
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] -> Bool
du_holds_908 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe du_elemT_898 (coe v2) (coe v1)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Program.LentTypes.add
d_add_916 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_add_916 ~v0 v1 v2 v3 = du_add_916 v1 v2 v3
du_add_916 ::
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
du_add_916 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe du_holds_908 (coe v3) (coe v0))
                (coe
                   MAlonzo.Code.Data.Bool.Base.d_not_22
                   (coe du_elemT_898 (coe v4) (coe v2))))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v4) (coe v2))
             (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Program.LentTypes.stepL
d_stepL_926 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_stepL_926 ~v0 v1 v2 = du_stepL_926 v1 v2
du_stepL_926 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
du_stepL_926 v0 v1
  = case coe v0 of
      [] -> coe v1
      (:) v2 v3
        -> coe
             du_add_916 (coe v1) (coe v2) (coe du_stepL_926 (coe v3) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Program.LentTypes.iter
d_iter_936 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_iter_936 ~v0 v1 v2 v3 = du_iter_936 v1 v2 v3
du_iter_936 ::
  Integer ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
du_iter_936 v0 v1 v2
  = case coe v0 of
      0 -> coe v2
      _ -> let v3 = subInt (coe v0) (coe (1 :: Integer)) in
           coe
             (coe
                du_iter_936 (coe v3) (coe v1) (coe du_stepL_926 (coe v1) (coe v2)))
-- Once.LinCore.Bridge.Program.LentTypes.targets
d_targets_948 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_targets_948 ~v0 v1 = du_targets_948 v1
du_targets_948 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
du_targets_948 v0
  = case coe v0 of
      [] -> coe v0
      (:) v1 v2
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v4)
                    (coe du_targets_948 (coe v2))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Program.LentTypes.closed?
d_closed'63'_954 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] -> Bool
d_closed'63'_954 ~v0 v1 v2 = du_closed'63'_954 v1 v2
du_closed'63'_954 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] -> Bool
du_closed'63'_954 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      (:) v2 v3
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                    (coe
                       MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                       (coe
                          MAlonzo.Code.Data.Bool.Base.d_not_22
                          (coe du_holds_908 (coe v4) (coe v1)))
                       (coe du_elemT_898 (coe v5) (coe v1)))
                    (coe du_closed'63'_954 (coe v3) (coe v1))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Program.LentTypes.lentTys
d_lentTys_966 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_lentTys_966 ~v0 v1 = du_lentTys_966 v1
du_lentTys_966 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
du_lentTys_966 v0
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         du_closed'63'_954 (coe v0)
         (coe
            du_iter_936
            (coe
               addInt (coe (1 :: Integer))
               (coe MAlonzo.Code.Data.List.Base.du_length_268 v0))
            (coe v0) (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      (coe
         du_iter_936
         (coe
            addInt (coe (1 :: Integer))
            (coe MAlonzo.Code.Data.List.Base.du_length_268 v0))
         (coe v0) (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      (coe du_targets_948 (coe v0))
-- Once.LinCore.Bridge.Program.LentTypes.∧-l
d_'8743''45'l_976 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8743''45'l_976 = erased
-- Once.LinCore.Bridge.Program.LentTypes.∧-r
d_'8743''45'r_984 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8743''45'r_984 = erased
-- Once.LinCore.Bridge.Program.LentTypes.∨-r
d_'8744''45'r_992 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8744''45'r_992 = erased
-- Once.LinCore.Bridge.Program.LentTypes.∨-l′
d_'8744''45'l'8242'_1000 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8744''45'l'8242'_1000 = erased
-- Once.LinCore.Bridge.Program.LentTypes.∨-r′
d_'8744''45'r'8242'_1008 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8744''45'r'8242'_1008 = erased
-- Once.LinCore.Bridge.Program.LentTypes.closed-∈
d_closed'45''8712'_1022 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_closed'45''8712'_1022 = erased
-- Once.LinCore.Bridge.Program.LentTypes.elem-self
d_elem'45'self_1054 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_elem'45'self_1054 = erased
-- Once.LinCore.Bridge.Program.LentTypes.targets-∈
d_targets'45''8712'_1066 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_targets'45''8712'_1066 = erased
-- Once.LinCore.Bridge.Program.LentTypes.by-check
d_by'45'check_1094 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_by'45'check_1094 = erased
-- Once.LinCore.Bridge.Program.LentTypes.lent-closed
d_lent'45'closed_1122 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_lent'45'closed_1122 = erased
-- Once.LinCore.Bridge.Program.LentTypes._.l
d_l_1134 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_l_1134 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_l_1134 v1
du_l_1134 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
du_l_1134 v0
  = coe
      du_iter_936
      (coe
         addInt (coe (1 :: Integer))
         (coe MAlonzo.Code.Data.List.Base.du_length_268 v0))
      (coe v0) (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
