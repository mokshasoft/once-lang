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

module MAlonzo.Code.Once.LinCore.Image.Holds where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.Core.Values
import qualified MAlonzo.Code.Once.LinCore.Events.Semantics
import qualified MAlonzo.Code.Once.LinCore.Image.Configurations
import qualified MAlonzo.Code.Once.Res
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type

-- Once.LinCore.Image.Holds._.Heap
d_Heap_16 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  ()
d_Heap_16 = erased
-- Once.LinCore.Image.Holds._.Cfg
d_Cfg_26 a0 a1 a2 a3 = ()
-- Once.LinCore.Image.Holds._.Slots
d_Slots_30 a0 a1 a2 a3 = ()
-- Once.LinCore.Image.Holds._.Stk
d_Stk_32 a0 a1 a2 a3 = ()
-- Once.LinCore.Image.Holds._.Cfg.envs
d_envs_46 ::
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Cfg_1032 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978
d_envs_46 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Configurations.d_envs_1040 (coe v0)
-- Once.LinCore.Image.Holds._.Cfg.opds
d_opds_48 ::
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Cfg_1032 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968
d_opds_48 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Configurations.d_opds_1042 (coe v0)
-- Once.LinCore.Image.Holds.own
d_own_66 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer
d_own_66 ~v0 ~v1 ~v2 v3 v4 v5 = du_own_66 v3 v4 v5
du_own_66 ::
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer
du_own_66 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.Image.Configurations.C_'91''93''7497'_980
        -> coe (0 :: Integer)
      MAlonzo.Code.Once.LinCore.Image.Configurations.C_vw_986 v5 v6
        -> case coe v0 of
             (:) v7 v8 -> coe du_own_66 (coe v8) (coe v6) (coe v2)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Image.Configurations.C_ln_994 v6 v7 v8
        -> case coe v0 of
             (:) v9 v10
               -> case coe v9 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v11 v12
                      -> case coe v10 of
                           (:) v13 v14
                             -> coe
                                  addInt
                                  (coe
                                     MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
                                     (coe v12) (coe v7) (coe v2))
                                  (coe
                                     du_own_66
                                     (coe
                                        MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v11)
                                        (coe v14))
                                     (coe v8) (coe v2))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Image.Holds.held
d_held_86 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer
d_held_86 ~v0 ~v1 ~v2 v3 v4 v5 = du_held_86 v3 v4 v5
du_held_86 ::
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer
du_held_86 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.Image.Configurations.C_'91''93''738'_970
        -> coe (0 :: Integer)
      MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8759''738'__976 v5 v6
        -> case coe v0 of
             (:) v7 v8
               -> coe
                    addInt
                    (coe
                       MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576 (coe v7)
                       (coe v5) (coe v2))
                    (coe du_held_86 (coe v8) (coe v6) (coe v2))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Image.Holds.Owned
d_Owned_98 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Cfg_1032 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer
d_Owned_98 ~v0 ~v1 ~v2 v3 v4 v5 = du_Owned_98 v3 v4 v5
du_Owned_98 ::
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Cfg_1032 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer
du_Owned_98 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8741'__1044 v3 v4
        -> coe
             addInt
             (coe
                du_held_86
                (coe
                   MAlonzo.Code.Once.LinCore.Image.Configurations.d_ops_964 (coe v0))
                (coe v4) (coe v2))
             (coe
                du_own_66
                (coe
                   MAlonzo.Code.Once.LinCore.Image.Configurations.d_env_962 (coe v0))
                (coe v3) (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Image.Holds.Within
d_Within_106 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) -> ()
d_Within_106 = erased
