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
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.List.Relation.Unary.Any
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.Core.Values
import qualified MAlonzo.Code.Once.LinCore.Image.Configurations
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.Layout._.LTy
d_LTy_76 a0 a1 = ()
-- Once.LinCore.Layout._.Sh
d_Sh_778 a0 a1 = ()
-- Once.LinCore.Layout._.Sh.env
d_env_784 ::
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_env_784 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Configurations.d_env_962 (coe v0)
-- Once.LinCore.Layout._.Sh.ops
d_ops_786 ::
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_ops_786 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Configurations.d_ops_964 (coe v0)
-- Once.LinCore.Layout.ws
d_ws_792 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] -> Integer
d_ws_792 ~v0 ~v1 v2 = du_ws_792 v2
du_ws_792 ::
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] -> Integer
du_ws_792 v0
  = case coe v0 of
      [] -> coe (0 :: Integer)
      (:) v1 v2
        -> coe
             addInt
             (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v1))
             (coe du_ws_792 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Layout.eoff
d_eoff_802 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> Integer
d_eoff_802 ~v0 ~v1 ~v2 v3 v4 = du_eoff_802 v3 v4
du_eoff_802 ::
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> Integer
du_eoff_802 v0 v1
  = case coe v1 of
      MAlonzo.Code.Data.List.Relation.Unary.Any.C_here_46 v4
        -> case coe v0 of
             (:) v5 v6 -> coe du_ws_792 (coe v6)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Data.List.Relation.Unary.Any.C_there_54 v4
        -> case coe v0 of
             (:) v5 v6 -> coe du_eoff_802 (coe v6) (coe v4)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Layout.envW
d_envW_808 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 -> Integer
d_envW_808 ~v0 ~v1 v2 = du_envW_808 v2
du_envW_808 ::
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 -> Integer
du_envW_808 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v1 v2
        -> coe du_ws_792 (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Layout.opW
d_opW_814 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 -> Integer
d_opW_814 ~v0 ~v1 v2 = du_opW_814 v2
du_opW_814 ::
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 -> Integer
du_opW_814 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Image.Configurations.C__'8739'__966 v1 v2
        -> coe du_ws_792 (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Layout.at
d_at_820 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_at_820 ~v0 ~v1 v2 = du_at_820 v2
du_at_820 ::
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_at_820 v0
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe du_envW_808 (coe v0)) (coe du_opW_814 (coe v0))
