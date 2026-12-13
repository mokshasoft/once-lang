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
d_Sh_762 a0 a1 = ()
-- Once.LinCore.Layout._.Sh.env
d_env_768 ::
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_936 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_env_768 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Configurations.d_env_942 (coe v0)
-- Once.LinCore.Layout._.Sh.ops
d_ops_770 ::
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_936 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_ops_770 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Configurations.d_ops_944 (coe v0)
-- Once.LinCore.Layout._.Codeᴵ
d_Code'7477'_784 a0 a1 a2 a3 = ()
-- Once.LinCore.Layout._.Insᴵ
d_Ins'7477'_786 a0 a1 a2 a3 = ()
-- Once.LinCore.Layout.ws
d_ws_1132 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] -> Integer
d_ws_1132 ~v0 ~v1 v2 = du_ws_1132 v2
du_ws_1132 ::
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] -> Integer
du_ws_1132 v0
  = case coe v0 of
      [] -> coe (0 :: Integer)
      (:) v1 v2
        -> coe
             addInt (coe du_ws_1132 (coe v2))
             (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_810 (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Layout.eoff
d_eoff_1142 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> Integer
d_eoff_1142 ~v0 ~v1 ~v2 v3 v4 = du_eoff_1142 v3 v4
du_eoff_1142 ::
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> Integer
du_eoff_1142 v0 v1
  = case coe v1 of
      MAlonzo.Code.Data.List.Relation.Unary.Any.C_here_46 v4
        -> case coe v0 of
             (:) v5 v6 -> coe du_ws_1132 (coe v6)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Data.List.Relation.Unary.Any.C_there_54 v4
        -> case coe v0 of
             (:) v5 v6 -> coe du_eoff_1142 (coe v6) (coe v4)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Layout.envW
d_envW_1148 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_936 -> Integer
d_envW_1148 ~v0 ~v1 v2 = du_envW_1148 v2
du_envW_1148 ::
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_936 -> Integer
du_envW_1148 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__946 v1 v2
        -> coe du_ws_1132 (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Layout.opW
d_opW_1154 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_936 -> Integer
d_opW_1154 ~v0 ~v1 v2 = du_opW_1154 v2
du_opW_1154 ::
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_936 -> Integer
du_opW_1154 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__946 v1 v2
        -> coe du_ws_1132 (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Layout._⊔²_
d__'8852''178'__1160 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d__'8852''178'__1160 ~v0 ~v1 v2 v3 = du__'8852''178'__1160 v2 v3
du__'8852''178'__1160 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du__'8852''178'__1160 v0 v1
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
d_at_1170 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_936 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_at_1170 ~v0 ~v1 v2 = du_at_1170 v2
du_at_1170 ::
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_936 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_at_1170 v0
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe du_envW_1148 (coe v0)) (coe du_opW_1154 (coe v0))
-- Once.LinCore.Layout.peakI
d_peakI_1178 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_936 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_936 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Ins'7477'_1232 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_peakI_1178 v0 v1 v2 v3 v4
  = let v5
          = coe
              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe (0 :: Integer))
              (coe (0 :: Integer)) in
    coe
      (case coe v4 of
         MAlonzo.Code.Once.LinCore.Image.Machine.C_swap_1262
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__946 v10 v11
                  -> case coe v11 of
                       (:) v12 v13
                         -> case coe v13 of
                              (:) v14 v15
                                -> case coe v3 of
                                     MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__946 v16 v17
                                       -> case coe v17 of
                                            (:) v18 v19
                                              -> case coe v19 of
                                                   (:) v20 v21
                                                     -> coe
                                                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                          (coe (0 :: Integer))
                                                          (coe
                                                             addInt (coe du_ws_1132 (coe v11))
                                                             (coe
                                                                MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_810
                                                                (coe v12)))
                                                   _ -> coe v5
                                            _ -> coe v5
                                     _ -> MAlonzo.RTE.mazUnreachableError
                              _ -> coe v5
                       _ -> coe v5
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.Image.Machine.C_prim_1282 v6 v7 v12
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__946 v13 v14
                  -> case coe v14 of
                       (:) v15 v16
                         -> case coe v3 of
                              MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__946 v17 v18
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
                                                                    (coe du_ws_1132 (coe v14))
                                                                    (coe
                                                                       MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_810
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
                                                                                            du_ws_1132
                                                                                            (coe
                                                                                               v14))
                                                                                         (coe
                                                                                            MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_810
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
         MAlonzo.Code.Once.LinCore.Image.Machine.C_xchg_1472
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__946 v11 v12
                  -> case coe v12 of
                       (:) v13 v14
                         -> case coe v13 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v15
                                -> case coe v14 of
                                     (:) v16 v17
                                       -> case coe v3 of
                                            MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__946 v18 v19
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
                                                                              du_ws_1132 (coe v12))
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_810
                                                                              (coe v16)))
                                                                 _ -> coe v5
                                                          _ -> coe v5
                                                   _ -> coe v5
                                            _ -> MAlonzo.RTE.mazUnreachableError
                                     _ -> coe v5
                              _ -> coe v5
                       _ -> coe v5
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.Image.Machine.C_lcopy_1514 v9
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__946 v10 v11
                  -> case coe v10 of
                       (:) v12 v13
                         -> case coe v12 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v14
                                -> case coe v11 of
                                     (:) v15 v16
                                       -> case coe v3 of
                                            MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__946 v17 v18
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
                                                                                 du_ws_1132
                                                                                 (coe v16)))
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_810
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
         MAlonzo.Code.Once.LinCore.Image.Machine.C_loop_1618 v11 v12
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__946 v13 v14
                  -> case coe v13 of
                       (:) v15 v16
                         -> case coe v14 of
                              (:) v17 v18
                                -> case coe v3 of
                                     MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__946 v19 v20
                                       -> case coe v19 of
                                            (:) v21 v22
                                              -> case coe v20 of
                                                   (:) v23 v24
                                                     -> coe
                                                          du_peakC_1184 (coe v0) (coe v1) (coe v2)
                                                          (coe v12)
                                                   _ -> coe v5
                                            _ -> coe v5
                                     _ -> MAlonzo.RTE.mazUnreachableError
                              _ -> coe v5
                       _ -> coe v5
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> coe v5)
-- Once.LinCore.Layout.peakC
d_peakC_1184 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_936 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_936 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1230 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_peakC_1184 v0 v1 v2 ~v3 v4 = du_peakC_1184 v0 v1 v2 v4
du_peakC_1184 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_936 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1230 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_peakC_1184 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.LinCore.Image.Machine.C_end_1656
        -> coe du_at_1170 (coe v2)
      MAlonzo.Code.Once.LinCore.Image.Machine.C__'10814'__1664 v5 v7 v8
        -> coe
             du__'8852''178'__1160 (coe du_at_1170 (coe v2))
             (coe
                du__'8852''178'__1160
                (coe d_peakI_1178 (coe v0) (coe v1) (coe v2) (coe v5) (coe v7))
                (coe du_peakC_1184 (coe v0) (coe v1) (coe v5) (coe v8)))
      MAlonzo.Code.Once.LinCore.Image.Machine.C_case_1676 v9 v10
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__946 v11 v12
               -> case coe v12 of
                    (:) v13 v14
                      -> case coe v13 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v15 v16
                             -> coe
                                  du__'8852''178'__1160 (coe du_at_1170 (coe v2))
                                  (coe
                                     du__'8852''178'__1160
                                     (coe
                                        du_peakC_1184 (coe v0) (coe v1)
                                        (coe
                                           MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__946
                                           (coe v11)
                                           (coe
                                              MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v15)
                                              (coe v14)))
                                        (coe v9))
                                     (coe
                                        du_peakC_1184 (coe v0) (coe v1)
                                        (coe
                                           MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__946
                                           (coe v11)
                                           (coe
                                              MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v16)
                                              (coe v14)))
                                        (coe v10)))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Image.Machine.C_ecase_1688 v9 v10
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__946 v11 v12
               -> case coe v11 of
                    (:) v13 v14
                      -> case coe v13 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v15 v16
                             -> coe
                                  du__'8852''178'__1160 (coe du_at_1170 (coe v2))
                                  (coe
                                     du__'8852''178'__1160
                                     (coe
                                        du_peakC_1184 (coe v0) (coe v1)
                                        (coe
                                           MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__946
                                           (coe
                                              MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v15)
                                              (coe v11))
                                           (coe v12))
                                        (coe v9))
                                     (coe
                                        du_peakC_1184 (coe v0) (coe v1)
                                        (coe
                                           MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__946
                                           (coe
                                              MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v16)
                                              (coe v11))
                                           (coe v12))
                                        (coe v10)))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Image.Machine.C_halted_1694
        -> coe du_at_1170 (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Layout.Frame
d_Frame_1248 a0 a1 = ()
data T_Frame_1248 = C_frame_1258 Integer Integer
-- Once.LinCore.Layout.Frame.EP
d_EP_1254 :: T_Frame_1248 -> Integer
d_EP_1254 v0
  = case coe v0 of
      C_frame_1258 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Layout.Frame.OP
d_OP_1256 :: T_Frame_1248 -> Integer
d_OP_1256 v0
  = case coe v0 of
      C_frame_1258 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Layout.budget
d_budget_1260 :: T_Frame_1248 -> Integer
d_budget_1260 v0
  = coe addInt (coe d_OP_1256 (coe v0)) (coe d_EP_1254 (coe v0))
-- Once.LinCore.Layout.frameOf
d_frameOf_1268 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_936 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_936 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1230 ->
  T_Frame_1248
d_frameOf_1268 v0 v1 v2 ~v3 v4 = du_frameOf_1268 v0 v1 v2 v4
du_frameOf_1268 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_936 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1230 ->
  T_Frame_1248
du_frameOf_1268 v0 v1 v2 v3
  = coe
      C_frame_1258
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
         (coe du_peakC_1184 (coe v0) (coe v1) (coe v2) (coe v3)))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
         (coe du_peakC_1184 (coe v0) (coe v1) (coe v2) (coe v3)))
-- Once.LinCore.Layout.opAt
d_opAt_1272 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  T_Frame_1248 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] -> Integer
d_opAt_1272 ~v0 ~v1 v2 v3 = du_opAt_1272 v2 v3
du_opAt_1272 ::
  T_Frame_1248 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] -> Integer
du_opAt_1272 v0 v1
  = coe
      MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22
      (addInt (coe d_OP_1256 (coe v0)) (coe d_EP_1254 (coe v0)))
      (coe du_ws_1132 (coe v1))
