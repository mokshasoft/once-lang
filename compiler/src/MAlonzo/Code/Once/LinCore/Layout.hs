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

module MAlonzo.Code.Once.LinCore.Layout where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Nat
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.List.Relation.Unary.Any
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.Core.Values
import qualified MAlonzo.Code.Once.LinCore.Image.Configurations
import qualified MAlonzo.Code.Once.LinCore.Image.Machine
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.Layout._.LTy
d_LTy_76 a0 a1 = ()
-- Once.LinCore.Layout._.Sh
d_Sh_768 a0 a1 = ()
-- Once.LinCore.Layout._.Sh.env
d_env_774 ::
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_942 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_env_774 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Configurations.d_env_948 (coe v0)
-- Once.LinCore.Layout._.Sh.ops
d_ops_776 ::
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_942 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_ops_776 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Configurations.d_ops_950 (coe v0)
-- Once.LinCore.Layout._.Codeᴵ
d_Code'7477'_790 a0 a1 a2 a3 = ()
-- Once.LinCore.Layout._.Insᴵ
d_Ins'7477'_792 a0 a1 a2 a3 = ()
-- Once.LinCore.Layout.ws
d_ws_1140 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] -> Integer
d_ws_1140 ~v0 ~v1 v2 = du_ws_1140 v2
du_ws_1140 ::
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] -> Integer
du_ws_1140 v0
  = case coe v0 of
      [] -> coe (0 :: Integer)
      (:) v1 v2
        -> coe
             addInt (coe du_ws_1140 (coe v2))
             (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_816 (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Layout.eoff
d_eoff_1150 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> Integer
d_eoff_1150 ~v0 ~v1 ~v2 v3 v4 = du_eoff_1150 v3 v4
du_eoff_1150 ::
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> Integer
du_eoff_1150 v0 v1
  = case coe v1 of
      MAlonzo.Code.Data.List.Relation.Unary.Any.C_here_46 v4
        -> case coe v0 of
             (:) v5 v6 -> coe du_ws_1140 (coe v6)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Data.List.Relation.Unary.Any.C_there_54 v4
        -> case coe v0 of
             (:) v5 v6 -> coe du_eoff_1150 (coe v6) (coe v4)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Layout.envW
d_envW_1156 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_942 -> Integer
d_envW_1156 ~v0 ~v1 v2 = du_envW_1156 v2
du_envW_1156 ::
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_942 -> Integer
du_envW_1156 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__952 v1 v2
        -> coe du_ws_1140 (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Layout.opW
d_opW_1162 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_942 -> Integer
d_opW_1162 ~v0 ~v1 v2 = du_opW_1162 v2
du_opW_1162 ::
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_942 -> Integer
du_opW_1162 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__952 v1 v2
        -> coe du_ws_1140 (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Layout._⊔²_
d__'8852''178'__1168 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d__'8852''178'__1168 ~v0 ~v1 v2 v3 = du__'8852''178'__1168 v2 v3
du__'8852''178'__1168 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du__'8852''178'__1168 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe MAlonzo.Code.Data.Nat.Base.d__'8852'__208 (coe v2) (coe v4))
                    (coe MAlonzo.Code.Data.Nat.Base.d__'8852'__208 (coe v3) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Layout.at
d_at_1178 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_942 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_at_1178 ~v0 ~v1 v2 = du_at_1178 v2
du_at_1178 ::
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_942 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_at_1178 v0
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe du_envW_1156 (coe v0)) (coe du_opW_1162 (coe v0))
-- Once.LinCore.Layout.peakI
d_peakI_1186 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_942 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_942 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Ins'7477'_1260 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_peakI_1186 v0 v1 v2 v3 v4
  = let v5
          = coe
              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe (0 :: Integer))
              (coe (0 :: Integer)) in
    coe
      (case coe v4 of
         MAlonzo.Code.Once.LinCore.Image.Machine.C_swap_1290
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__952 v10 v11
                  -> case coe v11 of
                       (:) v12 v13
                         -> case coe v13 of
                              (:) v14 v15
                                -> case coe v3 of
                                     MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__952 v16 v17
                                       -> case coe v17 of
                                            (:) v18 v19
                                              -> case coe v19 of
                                                   (:) v20 v21
                                                     -> coe
                                                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                          (coe (0 :: Integer))
                                                          (coe
                                                             addInt (coe du_ws_1140 (coe v11))
                                                             (coe
                                                                MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_816
                                                                (coe v12)))
                                                   _ -> coe v5
                                            _ -> coe v5
                                     _ -> MAlonzo.RTE.mazUnreachableError
                              _ -> coe v5
                       _ -> coe v5
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.Image.Machine.C_prim_1310 v6 v7 v12
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__952 v13 v14
                  -> case coe v14 of
                       (:) v15 v16
                         -> case coe v3 of
                              MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__952 v17 v18
                                -> case coe v18 of
                                     (:) v19 v20
                                       -> case coe v12 of
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920
                                              -> case coe v15 of
                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v24 v25
                                                     -> case coe v19 of
                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v26 v27
                                                            -> coe
                                                                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                 (coe (0 :: Integer))
                                                                 (coe
                                                                    addInt
                                                                    (coe du_ws_1140 (coe v14))
                                                                    (coe
                                                                       MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_816
                                                                       (coe v24)))
                                                          _ -> coe v5
                                                   _ -> coe v5
                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_ldist_974
                                              -> case coe v15 of
                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v25 v26
                                                     -> case coe v26 of
                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v27 v28
                                                            -> case coe v19 of
                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v29 v30
                                                                   -> case coe v29 of
                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v31 v32
                                                                          -> case coe v30 of
                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v33 v34
                                                                                 -> coe
                                                                                      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                                      (coe
                                                                                         (0 ::
                                                                                            Integer))
                                                                                      (coe
                                                                                         addInt
                                                                                         (coe
                                                                                            du_ws_1140
                                                                                            (coe
                                                                                               v14))
                                                                                         (coe
                                                                                            MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_816
                                                                                            (coe
                                                                                               v25)))
                                                                               _ -> coe v5
                                                                        _ -> coe v5
                                                                 _ -> coe v5
                                                          _ -> coe v5
                                                   _ -> coe v5
                                            _ -> coe v5
                                     _ -> coe v5
                              _ -> MAlonzo.RTE.mazUnreachableError
                       _ -> coe v5
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.Image.Machine.C_xchg_1500
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__952 v11 v12
                  -> case coe v12 of
                       (:) v13 v14
                         -> case coe v13 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v15
                                -> case coe v14 of
                                     (:) v16 v17
                                       -> case coe v3 of
                                            MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__952 v18 v19
                                              -> case coe v19 of
                                                   (:) v20 v21
                                                     -> case coe v20 of
                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v22
                                                            -> case coe v21 of
                                                                 (:) v23 v24
                                                                   -> coe
                                                                        MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                        (coe (0 :: Integer))
                                                                        (coe
                                                                           addInt
                                                                           (coe
                                                                              du_ws_1140 (coe v12))
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_816
                                                                              (coe v16)))
                                                                 _ -> coe v5
                                                          _ -> coe v5
                                                   _ -> coe v5
                                            _ -> MAlonzo.RTE.mazUnreachableError
                                     _ -> coe v5
                              _ -> coe v5
                       _ -> coe v5
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.Image.Machine.C_lcopy_1542 v9
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__952 v10 v11
                  -> case coe v10 of
                       (:) v12 v13
                         -> case coe v12 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v14
                                -> case coe v11 of
                                     (:) v15 v16
                                       -> case coe v3 of
                                            MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__952 v17 v18
                                              -> case coe v17 of
                                                   (:) v19 v20
                                                     -> case coe v19 of
                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v21
                                                            -> case coe v18 of
                                                                 (:) v22 v23
                                                                   -> coe
                                                                        MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                        (coe (0 :: Integer))
                                                                        (coe
                                                                           addInt
                                                                           (coe
                                                                              addInt
                                                                              (coe (4 :: Integer))
                                                                              (coe
                                                                                 du_ws_1140
                                                                                 (coe v16)))
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_816
                                                                              (coe
                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                                                                 (coe v14)
                                                                                 (coe v12))))
                                                                 _ -> coe v5
                                                          _ -> coe v5
                                                   _ -> coe v5
                                            _ -> MAlonzo.RTE.mazUnreachableError
                                     _ -> coe v5
                              _ -> coe v5
                       _ -> coe v5
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.Image.Machine.C_loop_1646 v11 v12
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__952 v13 v14
                  -> case coe v13 of
                       (:) v15 v16
                         -> case coe v14 of
                              (:) v17 v18
                                -> case coe v3 of
                                     MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__952 v19 v20
                                       -> case coe v19 of
                                            (:) v21 v22
                                              -> case coe v20 of
                                                   (:) v23 v24
                                                     -> coe
                                                          du_peakC_1192 (coe v0) (coe v1) (coe v2)
                                                          (coe v12)
                                                   _ -> coe v5
                                            _ -> coe v5
                                     _ -> MAlonzo.RTE.mazUnreachableError
                              _ -> coe v5
                       _ -> coe v5
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> coe v5)
-- Once.LinCore.Layout.peakC
d_peakC_1192 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_942 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_942 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1258 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_peakC_1192 v0 v1 v2 ~v3 v4 = du_peakC_1192 v0 v1 v2 v4
du_peakC_1192 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_942 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1258 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_peakC_1192 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.LinCore.Image.Machine.C_end_1684
        -> coe du_at_1178 (coe v2)
      MAlonzo.Code.Once.LinCore.Image.Machine.C__'10814'__1692 v5 v7 v8
        -> coe
             du__'8852''178'__1168 (coe du_at_1178 (coe v2))
             (coe
                du__'8852''178'__1168
                (coe d_peakI_1186 (coe v0) (coe v1) (coe v2) (coe v5) (coe v7))
                (coe du_peakC_1192 (coe v0) (coe v1) (coe v5) (coe v8)))
      MAlonzo.Code.Once.LinCore.Image.Machine.C_case_1704 v9 v10
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__952 v11 v12
               -> case coe v12 of
                    (:) v13 v14
                      -> case coe v13 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v15 v16
                             -> coe
                                  du__'8852''178'__1168 (coe du_at_1178 (coe v2))
                                  (coe
                                     du__'8852''178'__1168
                                     (coe
                                        du_peakC_1192 (coe v0) (coe v1)
                                        (coe
                                           MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__952
                                           (coe v11)
                                           (coe
                                              MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v15)
                                              (coe v14)))
                                        (coe v9))
                                     (coe
                                        du_peakC_1192 (coe v0) (coe v1)
                                        (coe
                                           MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__952
                                           (coe v11)
                                           (coe
                                              MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v16)
                                              (coe v14)))
                                        (coe v10)))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Image.Machine.C_ecase_1716 v9 v10
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__952 v11 v12
               -> case coe v11 of
                    (:) v13 v14
                      -> case coe v13 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v15 v16
                             -> coe
                                  du__'8852''178'__1168 (coe du_at_1178 (coe v2))
                                  (coe
                                     du__'8852''178'__1168
                                     (coe
                                        du_peakC_1192 (coe v0) (coe v1)
                                        (coe
                                           MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__952
                                           (coe
                                              MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v15)
                                              (coe v11))
                                           (coe v12))
                                        (coe v9))
                                     (coe
                                        du_peakC_1192 (coe v0) (coe v1)
                                        (coe
                                           MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__952
                                           (coe
                                              MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v16)
                                              (coe v11))
                                           (coe v12))
                                        (coe v10)))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Image.Machine.C_halted_1722
        -> coe du_at_1178 (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Layout.Frame
d_Frame_1256 a0 a1 = ()
data T_Frame_1256 = C_frame_1266 Integer Integer
-- Once.LinCore.Layout.Frame.EP
d_EP_1262 :: T_Frame_1256 -> Integer
d_EP_1262 v0
  = case coe v0 of
      C_frame_1266 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Layout.Frame.OP
d_OP_1264 :: T_Frame_1256 -> Integer
d_OP_1264 v0
  = case coe v0 of
      C_frame_1266 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Layout.budget
d_budget_1268 :: T_Frame_1256 -> Integer
d_budget_1268 v0
  = coe addInt (coe d_OP_1264 (coe v0)) (coe d_EP_1262 (coe v0))
-- Once.LinCore.Layout.frameOf
d_frameOf_1276 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_942 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_942 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1258 ->
  T_Frame_1256
d_frameOf_1276 v0 v1 v2 ~v3 v4 = du_frameOf_1276 v0 v1 v2 v4
du_frameOf_1276 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_942 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1258 ->
  T_Frame_1256
du_frameOf_1276 v0 v1 v2 v3
  = coe
      C_frame_1266
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
         (coe du_peakC_1192 (coe v0) (coe v1) (coe v2) (coe v3)))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
         (coe du_peakC_1192 (coe v0) (coe v1) (coe v2) (coe v3)))
-- Once.LinCore.Layout.envAt
d_envAt_1280 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] -> Integer
d_envAt_1280 ~v0 ~v1 v2 = du_envAt_1280 v2
du_envAt_1280 ::
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] -> Integer
du_envAt_1280 v0 = coe du_ws_1140 (coe v0)
-- Once.LinCore.Layout.opAt
d_opAt_1284 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  T_Frame_1256 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] -> Integer
d_opAt_1284 ~v0 ~v1 v2 v3 = du_opAt_1284 v2 v3
du_opAt_1284 ::
  T_Frame_1256 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] -> Integer
du_opAt_1284 v0 v1
  = coe
      MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22
      (addInt (coe d_OP_1264 (coe v0)) (coe d_EP_1262 (coe v0)))
      (coe du_ws_1140 (coe v1))
