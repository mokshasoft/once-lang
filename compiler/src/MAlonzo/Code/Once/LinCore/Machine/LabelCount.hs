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

module MAlonzo.Code.Once.LinCore.Machine.LabelCount where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Data.Irrelevant
import qualified MAlonzo.Code.Data.List.Relation.Unary.All
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Data.Nat.Properties
import qualified MAlonzo.Code.Once.CCC.FrameSemantics
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.CCC.Machine.Flat
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore

-- Once.LinCore.Machine.LabelCount._.fetch
d_fetch_12 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758
d_fetch_12 ~v0 = du_fetch_12
du_fetch_12 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758
du_fetch_12 = coe MAlonzo.Code.Once.CCC.Machine.Flat.du_fetch_306
-- Once.LinCore.Machine.LabelCount._.fl-at
d_fl'45'at_14 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> Integer -> Maybe Integer
d_fl'45'at_14 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fl'45'at_188 (coe v0)
-- Once.LinCore.Machine.LabelCount._.fl-go
d_fl'45'go_16 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> Integer -> Maybe Integer
d_fl'45'go_16 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fl'45'go_186 (coe v0)
-- Once.LinCore.Machine.LabelCount._.fl-label-match
d_fl'45'label'45'match_18 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> Integer -> Maybe Integer
d_fl'45'label'45'match_18 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.d_fl'45'label'45'match_190
      (coe v0)
-- Once.LinCore.Machine.LabelCount._.label-of?
d_label'45'of'63'_20 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_LabelId_6
d_label'45'of'63'_20 ~v0 = du_label'45'of'63'_20
du_label'45'of'63'_20 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_LabelId_6
du_label'45'of'63'_20
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.du_label'45'of'63'_182
-- Once.LinCore.Machine.LabelCount.NL
d_NL_26 a0 a1 a2 = ()
data T_NL_26 = C_nl_40
-- Once.LinCore.Machine.LabelCount.NL.nl-f
d_nl'45'f_38 ::
  T_NL_26 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nl'45'f_38 = erased
-- Once.LinCore.Machine.LabelCount.bit
d_bit_42 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool -> Integer
d_bit_42 ~v0 v1 = du_bit_42 v1
du_bit_42 :: Bool -> Integer
du_bit_42 v0
  = if coe v0 then coe (1 :: Integer) else coe (0 :: Integer)
-- Once.LinCore.Machine.LabelCount.labN
d_labN_44 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> Integer
d_labN_44 ~v0 v1 v2 = du_labN_44 v1 v2
du_labN_44 ::
  Maybe MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> Integer
du_labN_44 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             du_bit_42
             (coe
                MAlonzo.Code.Once.CCC.Label.d__'8801''7495''7477'__58 (coe v2)
                (coe v1))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe (0 :: Integer)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Machine.LabelCount.cnt
d_cnt_52 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  Integer
d_cnt_52 ~v0 v1 v2 = du_cnt_52 v1 v2
du_cnt_52 ::
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  Integer
du_cnt_52 v0 v1
  = case coe v1 of
      [] -> coe (0 :: Integer)
      (:) v2 v3
        -> coe
             addInt (coe du_cnt_52 (coe v0) (coe v3))
             (coe
                du_labN_44
                (coe
                   MAlonzo.Code.Once.CCC.Machine.Flat.du_label'45'of'63'_182 (coe v2))
                (coe v0))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Machine.LabelCount.cnt-++
d_cnt'45''43''43'_68 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_cnt'45''43''43'_68 = erased
-- Once.LinCore.Machine.LabelCount.cnt-NL
d_cnt'45'NL_88 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_cnt'45'NL_88 = erased
-- Once.LinCore.Machine.LabelCount._.go
d_go_108 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  T_NL_26 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_108 = erased
-- Once.LinCore.Machine.LabelCount.lab-x
d_lab'45'x_122 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_lab'45'x_122 = erased
-- Once.LinCore.Machine.LabelCount.le-+
d_le'45''43'_130 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_le'45''43'_130 ~v0 ~v1 v2 v3 = du_le'45''43'_130 v2 v3
du_le'45''43'_130 ::
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_le'45''43'_130 v0 v1
  = coe
      MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908 (coe v1)
      (coe
         MAlonzo.Code.Data.Nat.Properties.du_m'8804'n'43'm_3636 (coe v0))
-- Once.LinCore.Machine.LabelCount.cnt-at
d_cnt'45'at_144 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_cnt'45'at_144 ~v0 v1 v2 v3 ~v4 = du_cnt'45'at_144 v1 v2 v3
du_cnt'45'at_144 ::
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_cnt'45'at_144 v0 v1 v2
  = case coe v1 of
      (:) v3 v4
        -> case coe v2 of
             0 -> coe
                    MAlonzo.Code.Data.Nat.Base.C_s'8804's_34
                    (coe MAlonzo.Code.Data.Nat.Base.C_z'8804'n_26)
             _ -> let v5 = subInt (coe v2) (coe (1 :: Integer)) in
                  coe
                    (coe
                       du_le'45''43'_130 (coe du_cnt_52 (coe v0) (coe v4))
                       (coe du_cnt'45'at_144 (coe v0) (coe v4) (coe v5)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Machine.LabelCount._.just-inj
d_just'45'inj_162 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_just'45'inj_162 = erased
-- Once.LinCore.Machine.LabelCount.cnt-find
d_cnt'45'find_184 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_cnt'45'find_184 = erased
-- Once.LinCore.Machine.LabelCount._.just-inj
d_just'45'inj_206 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_just'45'inj_206 = erased
-- Once.LinCore.Machine.LabelCount._.go
d_go_210 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_210 = erased
-- Once.LinCore.Machine.LabelCount._.rest
d_rest_234 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_rest_234 = erased
-- Once.LinCore.Machine.LabelCount._.one
d_one_236 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_one_236 ~v0 v1 ~v2 v3 ~v4 v5 ~v6 ~v7 = du_one_236 v1 v3 v5
du_one_236 ::
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_one_236 v0 v1 v2
  = coe du_cnt'45'at_144 (coe v0) (coe v1) (coe v2)
-- Once.LinCore.Machine.LabelCount._.go
d_go_240 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_240 = erased
-- Once.LinCore.Machine.LabelCount._._.match
d_match_252 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_match_252 = erased
-- Once.LinCore.Machine.LabelCount._._._.⊥-elim′
d_'8869''45'elim'8242'_260 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8869''45'elim'8242'_260 = erased
-- Once.LinCore.Machine.LabelCount.cntI
d_cntI_266 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> Integer -> Integer -> Integer
d_cntI_266 ~v0 v1 v2 v3 = du_cntI_266 v1 v2 v3
du_cntI_266 :: Integer -> Integer -> Integer -> Integer
du_cntI_266 v0 v1 v2
  = case coe v2 of
      0 -> coe (0 :: Integer)
      _ -> let v3 = subInt (coe v2) (coe (1 :: Integer)) in
           coe
             (coe
                addInt
                (coe
                   du_cntI_266 (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1))
                   (coe v3))
                (coe du_bit_42 (coe eqInt (coe v1) (coe v0))))
-- Once.LinCore.Machine.LabelCount.cntI-split
d_cntI'45'split_286 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  Integer ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_cntI'45'split_286 = erased
-- Once.LinCore.Machine.LabelCount.bit-≡ᵇ-past
d_bit'45''8801''7495''45'past_312 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_bit'45''8801''7495''45'past_312 = erased
-- Once.LinCore.Machine.LabelCount._.go
d_go_326 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_326 = erased
-- Once.LinCore.Machine.LabelCount.cntI-past
d_cntI'45'past_338 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_cntI'45'past_338 = erased
-- Once.LinCore.Machine.LabelCount.cntI-≤1
d_cntI'45''8804'1_362 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer -> Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_cntI'45''8804'1_362 v0 v1 v2 v3
  = case coe v3 of
      0 -> coe MAlonzo.Code.Data.Nat.Base.C_z'8804'n_26
      _ -> let v4 = subInt (coe v3) (coe (1 :: Integer)) in
           coe
             (coe
                du_go_380 (coe v0) (coe v1) (coe v2) (coe v4)
                (coe eqInt (coe v2) (coe v1)))
-- Once.LinCore.Machine.LabelCount._.go
d_go_380 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  Integer ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_go_380 v0 v1 v2 v3 v4 ~v5 = du_go_380 v0 v1 v2 v3 v4
du_go_380 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  Integer -> Bool -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_go_380 v0 v1 v2 v3 v4
  = if coe v4
      then coe
             MAlonzo.Code.Data.Nat.Properties.d_'8804''45'refl_2900
             (coe (1 :: Integer))
      else coe
             d_cntI'45''8804'1_362 (coe v0) (coe v1)
             (coe addInt (coe (1 :: Integer)) (coe v2)) (coe v3)
